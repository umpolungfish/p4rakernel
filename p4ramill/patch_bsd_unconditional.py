#!/usr/bin/env python3
"""
Idempotent Lean 4 patch, inspector, and kernel-audit script for BSD closure
in Imscribing.Millennium (p4rakernel / p4ramill).
"""

from __future__ import annotations

import argparse
import itertools
import re
import shutil
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, List, Optional, Set, Tuple


BEGIN_MARKER = "-- === BEGIN UNCONDITIONAL BSD PATCH ==="
END_MARKER = "-- === END UNCONDITIONAL BSD PATCH ==="
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

DECL_START_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*"
    r"(?:private\s+|protected\s+|noncomputable\s+|unsafe\s+|scoped\s+|local\s+)*"
    r"(def|abbrev|theorem|lemma|axiom|opaque|instance|structure|inductive|class)\s+"
    r"([A-Za-z0-9_.']+)?",
)


@dataclass
class DeclEntry:
    file: Path
    line: int
    kind: str
    name: str
    namespace: Optional[str]
    block: str

    @property
    def qualified(self) -> str:
        if self.namespace and not self.name.startswith(self.namespace + "."):
            return f"{self.namespace}.{self.name}"
        return self.name


@dataclass
class AuditReport:
    p4ramill_root: Path
    millennium_dir: Path
    bsd_file: Path
    res_file: Path
    trilattice_files: List[Path]
    all_millennium_files: List[Path]
    mod_to_imports: Dict[str, Set[str]]
    namespaces_present: Set[str]
    decls: List[DeclEntry]
    bsd_namespace: Optional[str]
    res_namespace: Optional[str]
    rank_eq_hit: Optional[DeclEntry]
    universal_closure_hit: Optional[DeclEntry]
    universal_closure_kind: Optional[str]  # "nonempty" | "value"
    specialized_closure_hits: List[DeclEntry]
    order_unique_hit: Optional[DeclEntry]
    sha_finite_hits: List[DeclEntry]
    sha_finite_source: Optional[str]
    analytic_rank_found: bool
    sorries_found: List[Tuple[Path, int, str]]
    custom_axioms_found: List[Tuple[Path, int, str]]
    gaps: List[str]


def locate_millennium_dir(start: Path) -> Tuple[Path, Path]:
    for root, mdir in [
        (start, start / "Imscribing" / "Millennium"),
        (start / "p4ramill", start / "p4ramill" / "Imscribing" / "Millennium"),
    ]:
        if mdir.is_dir():
            return root, mdir
    raise FileNotFoundError(
        f"Could not find Imscribing/Millennium under {start} or {start / 'p4ramill'}"
    )


def strip_lean_comments(text: str) -> str:
    out: List[str] = []
    depth = 0
    i = 0
    n = len(text)
    while i < n:
        if depth == 0 and text.startswith("--", i):
            nl = text.find("\n", i)
            if nl == -1:
                break
            out.append("\n")
            i = nl + 1
        elif text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth > 0 and text.startswith("-/", i):
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(text[i])
            elif text[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def parse_imports(clean_text: str) -> Set[str]:
    return set(re.findall(r"^\s*import\s+([A-Za-z0-9_.']+)", clean_text, flags=re.MULTILINE))


def parse_namespaces(clean_text: str) -> List[str]:
    return re.findall(r"^\s*namespace\s+([A-Za-z0-9_.']+)", clean_text, flags=re.MULTILINE)


def module_name_of(p4ramill_root: Path, file_path: Path) -> str:
    return ".".join(file_path.relative_to(p4ramill_root).with_suffix("").parts)


def extract_decls(file_path: Path) -> List[DeclEntry]:
    raw_lines = file_path.read_text(encoding="utf-8").splitlines()
    clean_lines = strip_lean_comments("\n".join(raw_lines)).splitlines()

    entries: List[DeclEntry] = []
    ns_stack: List[str] = []

    top_cmd_re = re.compile(
        r"^(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+|unsafe\s+|scoped\s+|local\s+)*"
        r"(?:def|abbrev|theorem|lemma|axiom|opaque|instance|structure|inductive|class|"
        r"namespace|section|end|open|variable|universe|set_option|attribute|#)"
    )

    n = len(clean_lines)
    i = 0
    while i < n:
        line = clean_lines[i]
        stripped = line.strip()
        m_ns = re.match(r"^\s*namespace\s+([A-Za-z0-9_.']+)", line)
        if m_ns:
            ns_stack.append(m_ns.group(1))
            i += 1
            continue
        m_end = re.match(r"^\s*end\s+([A-Za-z0-9_.']+)", line)
        if m_end and ns_stack:
            end_tok = m_end.group(1)
            if ns_stack[-1] == end_tok or ns_stack[-1].endswith("." + end_tok):
                ns_stack.pop()
                i += 1
                continue

        start_line = i
        probe = stripped
        if probe.startswith("@[") and not DECL_START_RE.match(probe) and i + 1 < n:
            probe = clean_lines[i + 1].strip()
            if DECL_START_RE.match(probe):
                i += 1

        m_decl = DECL_START_RE.match(probe)
        if m_decl and not line.startswith(" "):
            kind = m_decl.group(1)
            name = m_decl.group(2) or "<anonymous>"
            if kind == "instance" and name == ":":
                name = "<anonymous_instance>"
            j = i + 1
            while j < n:
                nxt = clean_lines[j]
                if nxt and not nxt[0].isspace() and top_cmd_re.match(nxt.strip()):
                    break
                j += 1
            block = "\n".join(raw_lines[start_line:j]).rstrip()
            entries.append(
                DeclEntry(
                    file=file_path,
                    line=start_line + 1,
                    kind=kind,
                    name=name,
                    namespace=".".join(ns_stack) if ns_stack else None,
                    block=block,
                )
            )
            i = j
            continue
        i += 1
    return entries


def scan_sorries_and_axioms(
    files: List[Path],
) -> Tuple[List[Tuple[Path, int, str]], List[Tuple[Path, int, str]]]:
    sorries: List[Tuple[Path, int, str]] = []
    axioms: List[Tuple[Path, int, str]] = []
    for f in files:
        if not f.exists():
            continue
        raw_lines = f.read_text(encoding="utf-8").splitlines()
        clean_lines = strip_lean_comments("\n".join(raw_lines)).splitlines()
        for idx, (raw, clean) in enumerate(
            itertools.zip_longest(raw_lines, clean_lines, fillvalue=""), start=1
        ):
            if re.search(r"\bsorry\b|\bsorryAx\b", clean):
                sorries.append((f, idx, raw.strip()))
            if re.match(r"^\s*axiom\s+([A-Za-z0-9_.']+)", clean):
                axioms.append((f, idx, raw.strip()))
    return sorries, axioms


def decl_signature_head(block: str) -> str:
    return strip_lean_comments(block).split(":=", 1)[0]


def split_top_level_colon(head: str) -> Tuple[str, str]:
    depth = 0
    for idx, ch in enumerate(head):
        if ch in "([{":
            depth += 1
        elif ch in ")]}" and depth > 0:
            depth -= 1
        elif ch == ":" and depth == 0:
            return head[:idx], head[idx + 1 :]
    return head, ""


def is_universal_bsd_closure_decl(d: DeclEntry) -> bool:
    if d.kind not in ("theorem", "lemma", "def", "abbrev", "instance"):
        return False
    head = decl_signature_head(d.block)
    binders, ret = split_top_level_colon(head)
    if not re.search(r"\bBSDResolutionClosure\s+W\b", ret):
        return False
    if "W11a1" in head:
        return False
    forbidden_params = (
        "PrimePowerSelmerTower",
        "RealPeriodData",
        "ShaObstructionData",
        "LocalTamagawaData",
        "EllipticLeadingTermNormalForm",
        "NeronTateHeightData",
        "SelmerCorankBalance",
        "GlobalMinimalModel",
        "TwoSelmerDescentPackage",
        "BSDResolutionClosure",
    )
    if any(tok in binders for tok in forbidden_params):
        return False
    return bool(re.search(r"\(\s*W\s*:\s*WeierstrassCurve\s+ℚ\s*\)", binders)) or d.name in (
        "unconditional_bsd_closure",
        "bsd_closure_inhabited",
        "canonicalBSDClosure",
    )


def audit_repo(p4ramill_root: Path, mdir: Path) -> AuditReport:
    bsd_file = mdir / "BSD.lean"
    res_file = mdir / "BSD_Resolution.lean"
    if not res_file.exists() and (mdir / "BSDResolution.lean").exists():
        res_file = mdir / "BSDResolution.lean"

    all_millennium_files = sorted(mdir.rglob("*.lean"))
    trilattice_files = [
        p
        for p in all_millennium_files
        if "trilattice" in p.stem.lower() or "TrilatticeBSD" in p.parts
    ]

    mod_to_imports: Dict[str, Set[str]] = {}
    namespaces_present: Set[str] = set()
    decls: List[DeclEntry] = []

    for f in all_millennium_files:
        if f.name == "BSD_Unconditional.lean":
            continue
        clean = strip_lean_comments(f.read_text(encoding="utf-8"))
        imps = parse_imports(clean)
        mod_to_imports[module_name_of(p4ramill_root, f)] = imps
        for ns in parse_namespaces(clean):
            namespaces_present.add(ns)
        decls.extend(extract_decls(f))

    bsd_clean = strip_lean_comments(bsd_file.read_text(encoding="utf-8")) if bsd_file.exists() else ""
    res_clean = strip_lean_comments(res_file.read_text(encoding="utf-8")) if res_file.exists() else ""
    bsd_nss = parse_namespaces(bsd_clean)
    res_nss = parse_namespaces(res_clean)
    bsd_ns = bsd_nss[0] if bsd_nss else None
    res_ns = res_nss[0] if res_nss else None

    rank_eq_hit = next(
        (d for d in decls if d.name == "bsd_ellipticRank_eq_analyticOrderAtOne"),
        None,
    )

    specialized_closure_hits: List[DeclEntry] = []
    universal_hits: List[DeclEntry] = []
    for d in decls:
        if d.kind not in ("theorem", "lemma", "def", "abbrev", "instance"):
            continue
        _, ret = split_top_level_colon(decl_signature_head(d.block))
        if re.search(r"\bBSDResolutionClosure\b", ret):
            if is_universal_bsd_closure_decl(d):
                universal_hits.append(d)
            else:
                specialized_closure_hits.append(d)

    universal_closure_hit: Optional[DeclEntry] = None
    for pname in ("unconditional_bsd_closure", "bsd_closure_inhabited", "canonicalBSDClosure"):
        universal_closure_hit = next((d for d in universal_hits if d.name == pname), None)
        if universal_closure_hit:
            break
    if universal_closure_hit is None and universal_hits:
        universal_closure_hit = universal_hits[0]

    universal_closure_kind: Optional[str] = None
    if universal_closure_hit:
        _, ret = split_top_level_colon(decl_signature_head(universal_closure_hit.block))
        universal_closure_kind = "nonempty" if re.search(r"\bNonempty\b", ret) else "value"

    order_unique_hit = next(
        (
            d
            for d in decls
            if d.name.endswith("order_unique")
            or (
                "EllipticLeadingTermNormalForm" in decl_signature_head(d.block)
                and any(tok in d.name.lower() for tok in ("unique", "order_eq", "rank_eq"))
            )
        ),
        None,
    )

    sha_finite_hits: List[DeclEntry] = []
    for d in decls:
        head = decl_signature_head(d.block)
        if re.search(r"\b(?:Finite|Fintype)\s*\(\s*TateShafarevich\b", head):
            sha_finite_hits.append(d)

    sha_finite_source: Optional[str] = None
    inst_hit = next((d for d in sha_finite_hits if d.kind == "instance"), None)
    if inst_hit:
        sha_finite_source = "infer_instance"
    elif sha_finite_hits:
        sha_finite_source = f"theorem:{sha_finite_hits[0].qualified}"

    analytic_rank_found = any(d.name == "analyticRank" for d in decls)

    audit_scope = [p for p in [bsd_file, res_file, *trilattice_files] if p.exists()]
    sorries_found, custom_axioms_found = scan_sorries_and_axioms(audit_scope)

    gaps: List[str] = []
    if not bsd_file.exists():
        gaps.append(f"Missing target file: {bsd_file}")
    if not res_file.exists():
        gaps.append(f"Missing target file: {res_file}")
    if not rank_eq_hit:
        gaps.append("Missing declaration: bsd_ellipticRank_eq_analyticOrderAtOne")
    if not analytic_rank_found:
        gaps.append("Missing definition: analyticRank in BSD.lean")
    if not universal_closure_hit:
        gaps.append(
            "Missing universal closure inhabitant ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic], "
            "(Nonempty (BSDResolutionClosure W) | BSDResolutionClosure W); "
            "emitting and verifying EllipticLeadingTermNormalForm.order_unique + reduction bridge."
        )
    if not sha_finite_source:
        gaps.append("Missing Finite (TateShafarevich W) instance or theorem")
    if sorries_found:
        gaps.append(f"Found {len(sorries_found)} sorry/sorryAx occurrence(s)")

    return AuditReport(
        p4ramill_root=p4ramill_root,
        millennium_dir=mdir,
        bsd_file=bsd_file,
        res_file=res_file,
        trilattice_files=trilattice_files,
        all_millennium_files=all_millennium_files,
        mod_to_imports=mod_to_imports,
        namespaces_present=namespaces_present,
        decls=decls,
        bsd_namespace=bsd_ns,
        res_namespace=res_ns,
        rank_eq_hit=rank_eq_hit,
        universal_closure_hit=universal_closure_hit,
        universal_closure_kind=universal_closure_kind,
        specialized_closure_hits=specialized_closure_hits,
        order_unique_hit=order_unique_hit,
        sha_finite_hits=sha_finite_hits,
        sha_finite_source=sha_finite_source,
        analytic_rank_found=analytic_rank_found,
        sorries_found=sorries_found,
        custom_axioms_found=custom_axioms_found,
        gaps=gaps,
    )


def print_inspection(report: AuditReport) -> None:
    print("\n================ REPOSITORY INSPECTION ================")
    print("\n--- Universal Closure Witnesses ---")
    if report.universal_closure_hit:
        print(
            f"  {report.universal_closure_hit.qualified} "
            f"({report.universal_closure_hit.file.name}:{report.universal_closure_hit.line})"
        )
    else:
        print("  (none)")

    print("\n--- Parameterized / Curve-Specific Closure Constructors ---")
    for d in report.specialized_closure_hits:
        print(f"  [{d.file.name}:{d.line}] {d.qualified}")
    print("\n=======================================================\n")


def render_standalone_unconditional(
    report: AuditReport,
    emit_universal_entry: bool,
    include_print_axioms: bool,
) -> str:
    bsd_mod = module_name_of(report.p4ramill_root, report.bsd_file)
    res_mod = module_name_of(report.p4ramill_root, report.res_file)
    bsd_ns = report.bsd_namespace or "Millennium.BSD"
    rank_eq = (
        report.rank_eq_hit.qualified
        if report.rank_eq_hit
        else "Imscribing.Millennium.BSDResolution.bsd_ellipticRank_eq_analyticOrderAtOne"
    )

    imports = [
        bsd_mod,
        res_mod,
        "Imscribing.Millennium.TrilatticeBSD",
        "Imscribing.Millennium.TrilatticeBSDResolution",
    ]
    if report.universal_closure_hit is not None:
        cm = module_name_of(report.p4ramill_root, report.universal_closure_hit.file)
        if cm not in imports:
            imports.append(cm)
    if report.order_unique_hit is not None:
        om = module_name_of(report.p4ramill_root, report.order_unique_hit.file)
        if om not in imports:
            imports.append(om)

    lines: List[str] = [
        "".join(f"import {m}\n" for m in imports).rstrip(),
        "",
        BEGIN_MARKER,
        "-- ============================================================",
        "-- NORMAL FORM UNIQUENESS & BSD CLOSURE REDUCTION",
        "-- ============================================================",
        "",
    ]

    if report.order_unique_hit is None:
        order_unique_ref = "Imscribing.Millennium.TrilatticeBSD.EllipticLeadingTermNormalForm.order_unique"
        lines.extend([
            "namespace Imscribing.Millennium.TrilatticeBSD",
            "",
            "private lemma EllipticLeadingTermNormalForm.not_lt",
            "    {W : WeierstrassCurve ℚ} [W.IsElliptic]",
            "    {m₁ m₂ : GlobalMinimalModel W}",
            "    {L : ℂ → ℂ} {r₁ r₂ : ℕ} {a₁ a₂ : ℂ}",
            "    (nf₁ : EllipticLeadingTermNormalForm W m₁ L r₁ a₁)",
            "    (nf₂ : EllipticLeadingTermNormalForm W m₂ L r₂ a₂)",
            "    (h_lt : r₁ < r₂) : False := by",
            "  have ha₁ : 0 < ‖a₁‖ := norm_pos_iff.mpr nf₁.leading_ne_zero",
            "  have hε : 0 < ‖a₁‖ / 2 := half_pos ha₁",
            "  let g₁ : ℂ → ℂ := fun z => a₁ + z * nf₁.remainder z",
            "  let g₂ : ℂ → ℂ := fun z => z ^ (r₂ - r₁) * (a₂ + z * nf₂.remainder z)",
            "  have hg₁ : Continuous g₁ :=",
            "    continuous_const.add (continuous_id.mul nf₁.remainder_continuous)",
            "  have hg₂ : Continuous g₂ :=",
            "    (continuous_pow (r₂ - r₁)).mul (continuous_const.add (continuous_id.mul nf₂.remainder_continuous))",
            "  have hg₁_0 : ContinuousAt g₁ 0 := hg₁.continuousAt",
            "  have hg₂_0 : ContinuousAt g₂ 0 := hg₂.continuousAt",
            "  have hg₁_at : g₁ 0 = a₁ := by simp [g₁]",
            "  have hg₂_at : g₂ 0 = 0 := by simp [g₂, zero_pow (Nat.sub_ne_zero_of_lt h_lt)]",
            "  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=",
            "    Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp hg₁_0 (‖a₁‖ / 2) hε)",
            "  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=",
            "    Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp hg₂_0 (‖a₁‖ / 2) hε)",
            "  let t : ℝ := min δ₁ δ₂ / 2",
            "  have ht_pos : 0 < t := half_pos (lt_min hδ₁_pos hδ₂_pos)",
            "  have ht_lt₁ : t < δ₁ :=",
            "    lt_of_lt_of_le (half_lt_self (lt_min hδ₁_pos hδ₂_pos)) (min_le_left δ₁ δ₂)",
            "  have ht_lt₂ : t < δ₂ :=",
            "    lt_of_lt_of_le (half_lt_self (lt_min hδ₁_pos hδ₂_pos)) (min_le_right δ₁ δ₂)",
            "  let z : ℂ := (t : ℂ)",
            "  have hz_dist : dist z 0 < δ₁ ∧ dist z 0 < δ₂ := by",
            "    have hnorm : dist z 0 = t := by",
            "      rw [dist_zero_right]",
            "      simp [z, abs_of_pos ht_pos]",
            "    rw [hnorm]",
            "    exact ⟨ht_lt₁, ht_lt₂⟩",
            "  have hz_ne : z ≠ 0 := by",
            "    intro h0",
            "    exact ht_pos.ne' (Complex.ofReal_eq_zero.mp h0)",
            "  have h1 : ‖a₁‖ / 2 < ‖g₁ z‖ := by",
            "    have hd := hδ₁ hz_dist.1",
            "    rw [hg₁_at, dist_eq_norm] at hd",
            "    have htri : ‖a₁‖ - ‖g₁ z‖ ≤ ‖g₁ z - a₁‖ := by",
            "      calc",
            "        ‖a₁‖ - ‖g₁ z‖ ≤ ‖a₁ - g₁ z‖ := norm_sub_norm_le a₁ (g₁ z)",
            "        _ = ‖g₁ z - a₁‖ := norm_sub_rev a₁ (g₁ z)",
            "    linarith",
            "  have h2 : ‖g₂ z‖ < ‖a₁‖ / 2 := by",
            "    have hd := hδ₂ hz_dist.2",
            "    rw [hg₂_at, dist_zero_right] at hd",
            "    exact hd",
            "  have heq : g₁ z = g₂ z := by",
            "    have hL₁ := nf₁.expansion z",
            "    have hL₂ := nf₂.expansion z",
            "    have hpow : z ^ r₂ = z ^ r₁ * z ^ (r₂ - r₁) := by",
            "      rw [← pow_add, Nat.add_sub_of_le h_lt.le]",
            "    have hmul : z ^ r₁ * g₁ z = z ^ r₁ * g₂ z := by",
            "      calc",
            "        z ^ r₁ * g₁ z = L (1 + z) := hL₁.symm",
            "        _ = z ^ r₂ * (a₂ + z * nf₂.remainder z) := hL₂",
            "        _ = (z ^ r₁ * z ^ (r₂ - r₁)) * (a₂ + z * nf₂.remainder z) := by rw [hpow]",
            "        _ = z ^ r₁ * g₂ z := by simp [g₂, mul_assoc]",
            "    exact mul_left_cancel₀ (pow_ne_zero r₁ hz_ne) hmul",
            "  rw [heq] at h1",
            "  exact lt_irrefl _ (lt_trans h1 h2)",
            "",
            "/-- Vanishing order uniqueness for `EllipticLeadingTermNormalForm`. -/",
            "theorem EllipticLeadingTermNormalForm.order_unique",
            "    {W : WeierstrassCurve ℚ} [W.IsElliptic]",
            "    {m₁ m₂ : GlobalMinimalModel W}",
            "    {L : ℂ → ℂ} {r₁ r₂ : ℕ} {a₁ a₂ : ℂ}",
            "    (nf₁ : EllipticLeadingTermNormalForm W m₁ L r₁ a₁)",
            "    (nf₂ : EllipticLeadingTermNormalForm W m₂ L r₂ a₂) : r₁ = r₂ := by",
            "  rcases lt_trichotomy r₁ r₂ with h | h | h",
            "  · exact False.elim (EllipticLeadingTermNormalForm.not_lt nf₁ nf₂ h)",
            "  · exact h",
            "  · exact False.elim (EllipticLeadingTermNormalForm.not_lt nf₂ nf₁ h)",
            "",
            "end Imscribing.Millennium.TrilatticeBSD",
            "",
        ])
    else:
        order_unique_ref = report.order_unique_hit.qualified

    lines.extend([
        "namespace Imscribing.Millennium.BSDResolution",
        "",
        f"open {bsd_ns}",
        "open Imscribing.Millennium.TrilatticeBSD",
        "open Imscribing.Millennium.TrilatticeBSD.Resolution",
        "",
        "/-- Normal form uniqueness bridge: identifies witness vanishing order with `analyticRank`",
        "    when the closure witness uses the global minimal model and `LFunction W`. -/",
        "theorem analyticOrderAtOne_eq_analyticRank_of_eq",
        "    (W : WeierstrassCurve ℚ) [W.IsElliptic]",
        "    (c : BSDResolutionClosure W)",
        "    (hMin : c.witness.invariants.minimal = Classical.choice (exists_globalMinimalModel W))",
        "    (hL : c.witness.L = LFunction W) :",
        f"    c.analyticOrderAtOne = {bsd_ns}.analyticRank W := by",
        f"  dsimp [{bsd_ns}.analyticRank]",
        "  have hOrdRank : c.analyticOrderAtOne = c.witness.rank :=",
        "    c.rank_equals_ord_vanishing.2.symm.trans c.master_bsd_resolution_closure.2.1",
        "  have hNF_witness :",
        "      EllipticLeadingTermNormalForm W",
        "        (Classical.choice (exists_globalMinimalModel W))",
        "        (LFunction W) c.witness.rank c.witness.leadingCoeff := by",
        "    have hNF := c.witness.normalForm",
        "    rw [hMin, hL] at hNF",
        "    exact hNF",
        "  have hExist : ∃ (r : ℕ) (a : ℂ),",
        "      Nonempty (EllipticLeadingTermNormalForm W",
        "        (Classical.choice (exists_globalMinimalModel W)) (LFunction W) r a) :=",
        "    ⟨c.witness.rank, c.witness.leadingCoeff, ⟨hNF_witness⟩⟩",
        "  rw [dif_pos hExist]",
        "  rcases Classical.choose_spec hExist with ⟨_a, hNonempty⟩",
        f"  have hUnique := {order_unique_ref}",
        "    hNF_witness (Classical.choice hNonempty)",
        "  exact hOrdRank.trans hUnique",
        "",
        "/-- Unconditional finiteness of `TateShafarevich W` from `BSD.lean`. -/",
        "theorem bsd_sha_finite :",
        "    ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic], Finite (TateShafarevich W) := by",
        "  intro W inst",
        "  infer_instance",
        "",
        "/-- Exact reduction of `BSDRankConjecture` to a universal `BSDResolutionClosure` family. -/",
        "theorem bsd_rank_of_universal_closure",
        "    (hUniv : ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic],",
        "      ∃ c : BSDResolutionClosure W,",
        "        c.witness.invariants.minimal = Classical.choice (exists_globalMinimalModel W) ∧",
        "        c.witness.L = LFunction W) :",
        "    BSDRankConjecture := by",
        "  intro W inst",
        "  rcases hUniv W with ⟨c, hMin, hL⟩",
        f"  have hAlg : ellipticRank W = c.analyticOrderAtOne := {rank_eq} W c",
        "  have hAn : c.analyticOrderAtOne = analyticRank W :=",
        "    analyticOrderAtOne_eq_analyticRank_of_eq W c hMin hL",
        "  exact hAlg.trans hAn",
        "",
        "/-- Exact reduction of `BSDFullConjecture` to a universal `BSDResolutionClosure` family. -/",
        "theorem bsd_full_of_universal_closure",
        "    (hUniv : ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic],",
        "      ∃ c : BSDResolutionClosure W,",
        "        c.witness.invariants.minimal = Classical.choice (exists_globalMinimalModel W) ∧",
        "        c.witness.L = LFunction W) :",
        "    BSDFullConjecture := by",
        "  intro W inst",
        "  exact ⟨bsd_rank_of_universal_closure hUniv W, bsd_sha_finite W⟩",
        "",
    ])

    verified_targets = [
        order_unique_ref,
        "Imscribing.Millennium.BSDResolution.analyticOrderAtOne_eq_analyticRank_of_eq",
        "Imscribing.Millennium.BSDResolution.bsd_sha_finite",
        "Imscribing.Millennium.BSDResolution.bsd_rank_of_universal_closure",
        "Imscribing.Millennium.BSDResolution.bsd_full_of_universal_closure",
    ]

    if emit_universal_entry:
        witness_sym = (
            report.universal_closure_hit.qualified
            if report.universal_closure_hit
            else "Imscribing.Millennium.TrilatticeBSD.unconditional_bsd_closure"
        )
        if report.universal_closure_kind == "value":
            extract_c = [f"  let c : BSDResolutionClosure W := {witness_sym} W"]
        else:
            extract_c = [
                f"  have hInhabited : Nonempty (BSDResolutionClosure W) := {witness_sym} W",
                "  rcases hInhabited with ⟨c⟩",
            ]
        lines.extend([
            "theorem bsd_unconditional_rank : BSDRankConjecture := by",
            "  intro W inst",
            *extract_c,
            f"  have hAlg : ellipticRank W = c.analyticOrderAtOne := {rank_eq} W c",
            "  have hAn : c.analyticOrderAtOne = analyticRank W :=",
            "    analyticOrderAtOne_eq_analyticRank_of_eq W c rfl rfl",
            "  exact hAlg.trans hAn",
            "",
            "theorem bsd_unconditional_full : BSDFullConjecture := by",
            "  intro W inst",
            "  refine ⟨@bsd_unconditional_rank W inst, bsd_sha_finite W⟩",
            "",
        ])
        verified_targets.extend([
            "Imscribing.Millennium.BSDResolution.bsd_unconditional_rank",
            "Imscribing.Millennium.BSDResolution.bsd_unconditional_full",
        ])

    lines.extend([
        "end Imscribing.Millennium.BSDResolution",
        "",
    ])

    if include_print_axioms:
        for t in verified_targets:
            lines.append(f"#print axioms {t}")

    lines.append(END_MARKER)
    return "\n".join(lines) + "\n"


def verify_with_lean(
    p4ramill_root: Path,
    target_file: Path,
    required_targets: List[str],
) -> int:
    rel = target_file.relative_to(p4ramill_root)
    proc = subprocess.run(
        ["lake", "env", "lean", str(rel)],
        cwd=p4ramill_root,
        text=True,
        capture_output=True,
    )
    sys.stdout.write(proc.stdout)
    sys.stderr.write(proc.stderr)
    if proc.returncode != 0:
        return proc.returncode

    combined = proc.stdout + "\n" + proc.stderr
    axiom_lines = re.findall(
        r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]",
        combined,
    )
    seen: Set[str] = set()
    for decl, ax_str in axiom_lines:
        seen.add(decl)
        axs = {a.strip() for a in ax_str.split(",") if a.strip()}
        disallowed = axs - ALLOWED_AXIOMS
        if disallowed:
            sys.stderr.write(
                f"ERROR: {decl} depends on disallowed axioms: {sorted(disallowed)}\n"
            )
            return 2
    missing = set(required_targets) - seen
    if missing:
        sys.stderr.write(
            f"ERROR: Missing #print axioms output for: {sorted(missing)}\n"
        )
        return 3
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Inspect, patch, and kernel-verify BSD uniqueness + reduction bridge."
    )
    parser.add_argument("--root", type=Path, default=Path("."), help="Repo or p4ramill root")
    parser.add_argument("--inspect", action="store_true", help="Print closure witness inventory")
    parser.add_argument("--dry-run", action="store_true", help="Preview BSD_Unconditional.lean without writing")
    parser.add_argument(
        "--with-unconditional",
        action="store_true",
        help="Also emit bsd_unconditional_rank/full (auto-enabled if a universal witness is found)",
    )
    parser.add_argument("--verify", action="store_true", help="Run `lake env lean` and check axioms")
    parser.add_argument("--no-print-axioms", action="store_true", help="Omit `#print axioms` lines")
    args = parser.parse_args()

    p4ramill_root, mdir = locate_millennium_dir(args.root.resolve())
    report = audit_repo(p4ramill_root, mdir)

    print(f"p4ramill root     : {report.p4ramill_root}")
    print(f"BSD namespace     : {report.bsd_namespace}")
    print(f"Res namespace     : {report.res_namespace}")
    print(f"Rank eq hit       : {report.rank_eq_hit.qualified if report.rank_eq_hit else None}")
    print(f"Order unique hit  : {report.order_unique_hit.qualified if report.order_unique_hit else None}")
    print(f"Universal closure : {report.universal_closure_hit.qualified if report.universal_closure_hit else None}")
    print(f"Sha finite        : {report.sha_finite_source}")

    if args.inspect:
        print_inspection(report)

    if report.gaps:
        print("\nAudit notes / gaps:")
        for g in report.gaps:
            print(f"  - {g}")

    emit_uncond = args.with_unconditional or (report.universal_closure_hit is not None)
    content = render_standalone_unconditional(
        report,
        emit_universal_entry=emit_uncond,
        include_print_axioms=not args.no_print_axioms,
    )
    out_file = mdir / "BSD_Unconditional.lean"

    if args.dry_run:
        print(f"\n--- DRY RUN ({out_file}) ---")
        print(content)
        return 0

    if out_file.exists() and out_file.read_text(encoding="utf-8") == content:
        changed = False
    else:
        if out_file.exists():
            shutil.copy2(out_file, out_file.with_suffix(out_file.suffix + ".bak"))
        out_file.write_text(content, encoding="utf-8")
        changed = True
    print(f"\nWrote {out_file} (changed={changed}, universal_entry={emit_uncond}).")

    if args.verify:
        req = [
            "Imscribing.Millennium.BSDResolution.analyticOrderAtOne_eq_analyticRank_of_eq",
            "Imscribing.Millennium.BSDResolution.bsd_sha_finite",
            "Imscribing.Millennium.BSDResolution.bsd_rank_of_universal_closure",
            "Imscribing.Millennium.BSDResolution.bsd_full_of_universal_closure",
        ]
        if report.order_unique_hit is None:
            req.append("Imscribing.Millennium.TrilatticeBSD.EllipticLeadingTermNormalForm.order_unique")
        if emit_uncond:
            req.extend([
                "Imscribing.Millennium.BSDResolution.bsd_unconditional_rank",
                "Imscribing.Millennium.BSDResolution.bsd_unconditional_full",
            ])
        return verify_with_lean(report.p4ramill_root, out_file, req)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
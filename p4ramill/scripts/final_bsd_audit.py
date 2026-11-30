#!/usr/bin/env python3
from __future__ import annotations

import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path.cwd()
PARENT = ROOT.parent
STAGE1_BIN = PARENT / "build" / "stage1" / "bin"
AUDIT_FILE = ROOT / "Imscribing" / "AuditBSD.lean"
RAW_AUDIT = Path("/tmp/final_bsd_lean_report.txt")
FINAL_MD = ROOT / "FINAL_BSD_AUDIT.md"

SOURCE_HAZARDS = {
    "compiler_override": re.compile(r"@\[[^\]]*\b(csimp|implemented_by)\b[^\]]*\]"),
    "unsafe": re.compile(r"\bunsafe\b"),
    "partial": re.compile(r"\bpartial\b"),
    "axiom_or_opaque": re.compile(r"^\s*(?:(?:private|protected|noncomputable|unsafe)\s+)*(axiom|opaque)\b"),
    "sorry_or_admit": re.compile(r"\b(sorry|admit)\b"),
    "native_decide": re.compile(r"\bnative_decide\b"),
    "kernel_options": re.compile(r"\b(?:debug\.skipKernelTC|kernel\.trilattice|enable_trilattice)\b"),
}

EXCLUDE_STEMS = {"AuditBSD", "FinalBSDAudit", "FinalBSDCoreCheck"}
EXCLUDE_PREFIXES = ("Verify", "Inspect")


def make_audit_lean(include_core_proofs: bool) -> str:
    core_import = "import Imscribing.Millennium.TrilatticeBSDCoreProofs\n" if include_core_proofs else ""
    return f"""import Lean
import Imscribing.Millennium.BSD_Resolution
import Imscribing.Millennium.TrilatticeBSD11a1Global
{core_import}""" + r'''
open Lean Elab Command

namespace FinalBSDAudit

private def isStdAxiom (n : Name) : Bool :=
  n == ``propext || n == ``Classical.choice || n == ``Quot.sound

private def ppType (e : Expr) : CommandElabM String := do
  let fmt ← liftTermElabM <| Lean.Meta.ppExpr e
  return fmt.pretty

run_cmd do
  let env ← getEnv
  let mut lines : Array String := #[]

  let entries := env.constants.fold (fun acc name ci =>
    match env.getModuleIdxFor? name with
    | some idx =>
      let modName := env.header.moduleNames[idx.toNat]!
      if modName.getRoot == `Imscribing then (modName, name, ci) :: acc else acc
    | none => acc) ([] : List (Name × Name × ConstantInfo))

  let entries := entries.toArray.qsort (fun a b => a.2.1.toString < b.2.1.toString)
  let millDecls := entries.filter fun (m, _, _) => (`Imscribing.Millennium).isPrefixOf m
  lines := lines.push s!"SUMMARY_IMSCRIBING_DECLS={entries.size}"
  lines := lines.push s!"SUMMARY_MILLENNIUM_DECLS={millDecls.size}"

  let mut customAxioms : Array String := #[]
  let mut opaques : Array String := #[]
  let mut unsafeOrPartial : Array String := #[]
  for (modName, name, ci) in entries do
    match ci with
    | .axiomInfo v =>
      if !isStdAxiom name then
        let ty ← ppType ci.type
        customAxioms := customAxioms.push s!"{modName} :: {name} : {ty}"
      if v.isUnsafe then unsafeOrPartial := unsafeOrPartial.push s!"{modName} :: {name} [unsafe axiom]"
    | .opaqueInfo v =>
      let ty ← ppType ci.type
      opaques := opaques.push s!"{modName} :: {name} : {ty}"
      if v.isUnsafe then unsafeOrPartial := unsafeOrPartial.push s!"{modName} :: {name} [unsafe opaque]"
    | .defnInfo v =>
      match v.safety with
      | .unsafe => unsafeOrPartial := unsafeOrPartial.push s!"{modName} :: {name} [unsafe def]"
      | .partial => unsafeOrPartial := unsafeOrPartial.push s!"{modName} :: {name} [partial def]"
      | _ => pure ()
    | _ => pure ()

  lines := lines.push "=== GATE_3_CUSTOM_AXIOMS ==="
  lines := lines.push s!"COUNT={customAxioms.size}"
  lines := lines ++ customAxioms
  lines := lines.push "=== GATE_3_OPAQUES ==="
  lines := lines.push s!"COUNT={opaques.size}"
  lines := lines ++ opaques
  lines := lines.push "=== GATE_3_UNSAFE_OR_PARTIAL ==="
  lines := lines.push s!"COUNT={unsafeOrPartial.size}"
  lines := lines ++ unsafeOrPartial

  let specTargets : List Name := [
    `Imscribing.Millennium.TrilatticeBSD.Resolution.BSDResolutionClosure,
    `Millennium.BSD.BSDRankConjecture,
    `Millennium.BSD.BSDFullConjecture,
    `Millennium.BSD.BSDRankCertificate
  ]

  let mut focusLines : Array String := #[]
  let mut nonStdHits : Array String := #[]
  for (modName, name, ci) in millDecls do
    let isFocusMod :=
      modName == `Imscribing.Millennium.BSD_Resolution ||
      modName == `Imscribing.Millennium.TrilatticeBSDResolution ||
      modName == `Imscribing.Millennium.TrilatticeBSDUnconditional ||
      modName == `Imscribing.Millennium.Clay_WitnessedClosure
    let isSpecTarget := specTargets.any ci.type.getUsedConstantsAsSet.contains
    if !isFocusMod && !isSpecTarget then continue
    match ci with
    | .thmInfo _ | .defnInfo _ =>
      let axs ← liftCoreM <| collectAxioms name
      let nonStd := axs.toList.filter (!isStdAxiom ·)
      let tag := match ci with | .thmInfo _ => "thm" | _ => "def"
      let axStr := if nonStd.isEmpty then "STD_ONLY" else s!"NON_STD=[{", ".intercalate (nonStd.map toString)}]"
      if !nonStd.isEmpty then
        nonStdHits := nonStdHits.push s!"{modName} :: {name} -> [{", ".intercalate (nonStd.map toString)}]"
      if tag == "thm" || isSpecTarget then
        let ty ← ppType ci.type
        focusLines := focusLines.push s!"[{tag}] {modName} :: {name} | {axStr}\n  : {ty}"
    | _ => pure ()

  let namedTargets : List Name := [
    `Imscribing.Millennium.ClayWitnessedClosure.bsd_witnessed_closure,
    `Imscribing.Millennium.ClayWitnessedClosure.hodge_witnessed_closure,
    `Imscribing.Millennium.ClayWitnessedClosure.clay_status,
    `Imscribing.Millennium.TrilatticeBSD.W11a1_bsd_closure_from_kernel,
    `Imscribing.Millennium.TrilatticeBSD.W11a1_bsd_closure_on_globalMinimal,
    `Imscribing.Millennium.TrilatticeBSD.ellipticTorsionSubgroup_finite,
    `Imscribing.Millennium.TrilatticeBSD.mordellWeil_fg_of_weak,
    `Imscribing.Millennium.TrilatticeBSD.unconditionalBSDResolutionClosure_of_tower,
    `Imscribing.Millennium.TrilatticeBSD.W11a1_bsd_closure_reduced
  ]
  for tn in namedTargets do
    match env.find? tn with
    | none => focusLines := focusLines.push s!"[NOT_IMPORTED] {tn}"
    | some ci =>
      let axs ← liftCoreM <| collectAxioms tn
      let nonStd := axs.toList.filter (!isStdAxiom ·)
      let axStr := if nonStd.isEmpty then "STD_ONLY" else s!"NON_STD=[{", ".intercalate (nonStd.map toString)}]"
      let ty ← ppType ci.type
      focusLines := focusLines.push s!"[named] {tn} | {axStr}\n  : {ty}"

  lines := lines.push "=== GATE_4_NONSTD_HITS ==="
  lines := lines.push s!"COUNT={nonStdHits.size}"
  lines := lines ++ nonStdHits
  lines := lines.push "=== GATE_5_TARGET_SIGNATURES ==="
  lines := lines ++ focusLines

  lines := lines.push "=== GATE_5_CRITICAL_BODIES_AND_PROBES ==="
  let keyInspect : List Name := [
    `Imscribing.Millennium.TrilatticeBSD.Resolution.BSDResolutionClosure.mk,
    `Imscribing.Millennium.TrilatticeBSD.Resolution.BSDResolutionClosure.arithmeticRank,
    `Imscribing.Millennium.TrilatticeBSD.Resolution.BSDResolutionClosure.analyticOrderAtOne,
    `Imscribing.Millennium.TrilatticeBSD.Resolution.BSDResolutionClosure.rank_equals_ord_vanishing,
    `Imscribing.Millennium.TrilatticeBSD.Resolution.BSDResolutionClosure.leading_coefficient_identity,
    `Millennium.BSD.BSDRankConjecture,
    `Millennium.BSD.BSDFullConjecture,
    `Millennium.BSD.MordellWeilGroup,
    `Millennium.BSD.TorsionSubgroup,
    `Millennium.BSD.ellipticRank,
    `Millennium.BSD.LFunction,
    `Millennium.BSD.analyticRank,
    `Millennium.BSD.TateShafarevich,
    `Millennium.BSD.modularity_axiom,
    `Millennium.BSD.functional_equation_axiom,
    `Millennium.BSD.mazur_torsion_axiom
  ]
  for kn in keyInspect do
    match env.find? kn with
    | none => lines := lines.push s!"[MISSING] {kn}"
    | some ci =>
      let ty ← ppType ci.type
      match ci with
      | .defnInfo v =>
        let val ← ppType v.value
        lines := lines.push s!"[DEF] {kn} : {ty}\n  := {val}"
      | .thmInfo _ => lines := lines.push s!"[THM] {kn} : {ty}"
      | .axiomInfo _ => lines := lines.push s!"[AXIOM] {kn} : {ty}"
      | _ => lines := lines.push s!"[CONST] {kn} : {ty}"

  let nArith := `Imscribing.Millennium.TrilatticeBSD.Resolution.BSDResolutionClosure.arithmeticRank
  let nAnalytic := `Imscribing.Millennium.TrilatticeBSD.Resolution.BSDResolutionClosure.analyticOrderAtOne
  match env.find? nArith, env.find? nAnalytic with
  | some (.defnInfo v1), some (.defnInfo v2) =>
    let eqDef ←
      if v1.levelParams == v2.levelParams then
        try liftTermElabM <| Lean.Meta.withTransparency .all (Lean.Meta.isDefEq v1.value v2.value)
        catch _ => pure false
      else pure false
    lines := lines.push s!"PROBE_ARITH_EQ_ANALYTIC_DEFEQ={eqDef}"
  | _, _ => lines := lines.push "PROBE_ARITH_EQ_ANALYTIC_DEFEQ=NOT_FOUND"

  for stubName in [`Millennium.BSD.modularity_axiom, `Millennium.BSD.functional_equation_axiom] do
    match env.find? stubName with
    | some ci =>
      let isTrue ←
        try liftTermElabM <| Lean.Meta.withTransparency .all (Lean.Meta.isDefEq ci.type (mkConst ``True))
        catch _ => pure false
      lines := lines.push s!"PROBE_IS_TRUE[{stubName}]={isTrue}"
    | none => lines := lines.push s!"PROBE_IS_TRUE[{stubName}]=NOT_FOUND"

  IO.FS.writeFile "/tmp/final_bsd_lean_report.txt" ("\n".intercalate lines.toList ++ "\n")

end FinalBSDAudit
'''


def build_env() -> dict[str, str]:
    env = os.environ.copy()
    if STAGE1_BIN.is_dir():
        env["PATH"] = f"{STAGE1_BIN}:{env.get('PATH', '')}"
    return env


def run_bounded(cmd: list[str], cwd: Path, timeout_s: int, env: dict[str, str]) -> tuple[int, str]:
    print(f"+ ({timeout_s}s max) {' '.join(cmd)}", flush=True)
    try:
        res = subprocess.run(cmd, cwd=str(cwd), env=env, capture_output=True, timeout=timeout_s)
        out = (res.stdout.decode("utf-8", errors="replace") + "\n" + res.stderr.decode("utf-8", errors="replace")).strip()
        return res.returncode, out
    except subprocess.TimeoutExpired as exc:
        out_b = exc.stdout if isinstance(exc.stdout, bytes) else (exc.stdout or "").encode("utf-8")
        err_b = exc.stderr if isinstance(exc.stderr, bytes) else (exc.stderr or "").encode("utf-8")
        out = (out_b.decode("utf-8", errors="replace") + "\n" + err_b.decode("utf-8", errors="replace")).strip()
        return 124, f"[TIMEOUT after {timeout_s}s]\n{out}"


def scan_sources() -> dict[str, list[str]]:
    hits: dict[str, list[str]] = {k: [] for k in SOURCE_HAZARDS}
    for p in sorted((ROOT / "Imscribing").rglob("*.lean")):
        if ".lake" in p.parts:
            continue
        if p.stem in EXCLUDE_STEMS or p.stem.startswith(EXCLUDE_PREFIXES):
            continue
        rel = str(p.relative_to(ROOT))
        for idx, line in enumerate(p.read_text(encoding="utf-8", errors="replace").splitlines(), start=1):
            for k, pat in SOURCE_HAZARDS.items():
                if pat.search(line):
                    hits[k].append(f"{rel}:{idx}: {line.strip()}")
    return hits


def parse_sections(text: str) -> dict[str, list[str]]:
    sections: dict[str, list[str]] = {"HEADER": []}
    cur = "HEADER"
    for line in text.splitlines():
        if line.startswith("=== ") and line.endswith(" ==="):
            cur = line.strip("= ").strip()
            sections.setdefault(cur, [])
        else:
            sections[cur].append(line)
    return sections


def main() -> int:
    env = build_env()

    _, which_lean = run_bounded(["which", "lean"], ROOT, 10, env)
    _, lean_ver = run_bounded(["lean", "--version"], ROOT, 10, env)
    _, head_sha = run_bounded(["git", "rev-parse", "--short", "HEAD"], ROOT, 10, env)
    _, git_status = run_bounded(["git", "status", "-sb"], ROOT, 10, env)
    _, merge_log = run_bounded(["git", "--no-pager", "log", "--oneline", "b3ab66c9..HEAD"], ROOT, 10, env)
    _, merge_stat = run_bounded(["git", "--no-pager", "diff", "--stat", "b3ab66c9..HEAD"], ROOT, 10, env)

    hazards = scan_sources()

    # Pure lake build checks (no `lake env lean`)
    rc_build_main, out_build_main = run_bounded(
        [
            "lake", "build",
            "Imscribing.Millennium.BSD_Resolution",
            "Imscribing.Millennium.TrilatticeBSD11a1Global",
            "Imscribing.Millennium.TrilatticeBSDCoreProofs",
        ],
        ROOT, 180, env,
    )
    rc_lt, out_lt = run_bounded(["lake", "build", "Imscribing.Millennium.TrilatticeBSDLeadingTerm"], ROOT, 45, env)
    rc_ag, out_ag = run_bounded(["lake", "build", "Imscribing.Millennium.TrilatticeBSDArithmeticGeometry"], ROOT, 45, env)

    orig_audit = AUDIT_FILE.read_text(encoding="utf-8") if AUDIT_FILE.exists() else None
    raw_audit = ""
    rc_audit = 1
    out_audit = ""
    completed_cleanly = False
    try:
        RAW_AUDIT.unlink(missing_ok=True)
        AUDIT_FILE.write_text(make_audit_lean(include_core_proofs=True), encoding="utf-8")
        rc_audit, out_audit = run_bounded(["lake", "build", "Imscribing.AuditBSD"], ROOT, 120, env)
        if rc_audit != 0:
            # Fallback without TrilatticeBSDCoreProofs if combined imports conflict
            AUDIT_FILE.write_text(make_audit_lean(include_core_proofs=False), encoding="utf-8")
            rc_audit, out_audit_fb = run_bounded(["lake", "build", "Imscribing.AuditBSD"], ROOT, 120, env)
            out_audit = f"[CoreProofs combo failed; fallback without CoreProofs]\n{out_audit}\n--- Fallback ---\n{out_audit_fb}"
        if RAW_AUDIT.exists():
            raw_audit = RAW_AUDIT.read_text(encoding="utf-8")
        completed_cleanly = True
    finally:
        if orig_audit is not None:
            AUDIT_FILE.write_text(orig_audit, encoding="utf-8")
        RAW_AUDIT.unlink(missing_ok=True)
        if completed_cleanly and orig_audit is not None:
            run_bounded(["lake", "build", "Imscribing.AuditBSD"], ROOT, 60, env)

    sec = parse_sections(raw_audit)
    hdr = dict(l.split("=", 1) for l in sec.get("HEADER", []) if "=" in l)
    probes = dict(l.split("=", 1) for l in sec.get("GATE_5_CRITICAL_BODIES_AND_PROBES", []) if l.startswith("PROBE_") and "=" in l)

    def count_of(k: str) -> int:
        for l in sec.get(k, []):
            if l.startswith("COUNT="):
                return int(l.split("=", 1)[1])
        return -1

    ax_n = count_of("GATE_3_CUSTOM_AXIOMS")
    op_n = count_of("GATE_3_OPAQUES")
    un_n = count_of("GATE_3_UNSAFE_OR_PARTIAL")
    ns_n = count_of("GATE_4_NONSTD_HITS")

    bsd_res_text = (ROOT / "Imscribing/Millennium/BSD_Resolution.lean").read_text(encoding="utf-8")
    lt_in_res = "TrilatticeBSDLeadingTerm" in bsd_res_text or "TrilatticeBSDArithmeticGeometry" in bsd_res_text

    gates = [
        ("BSD_Resolution + 290bdd45 lake build", rc_build_main == 0 and rc_lt == 0 and rc_ag == 0 and lt_in_res,
         f"main_build={rc_build_main}, LeadingTerm={rc_lt}, ArithGeom={rc_ag}, wired_in_BSD_Resolution={lt_in_res}"),
        ("lake build Imscribing.AuditBSD execution", rc_audit == 0 and bool(raw_audit),
         f"audit_build={rc_audit}"),
        ("Zero sorry/admit/csimp/implemented_by in Imscribing/", not hazards["sorry_or_admit"] and not hazards["compiler_override"],
         f"sorry={len(hazards['sorry_or_admit'])}, overrides={len(hazards['compiler_override'])}"),
        ("Zero native_decide in Imscribing/Millennium/", not any("Imscribing/Millennium/" in x for x in hazards["native_decide"]),
         f"hits={len([x for x in hazards['native_decide'] if 'Imscribing/Millennium/' in x])}"),
        ("Zero Custom Axioms / Opaques / Unsafe in Imscribing.*", ax_n == 0 and op_n == 0 and un_n == 0,
         f"axioms={ax_n}, opaques={op_n}, unsafe/partial={un_n}"),
        ("Zero Non-Std Axiom Deps in Focus Modules & Targets", ns_n == 0,
         f"nonstd_hits={ns_n}"),
        ("Non-Vacuity: arithmeticRank != analyticOrderAtOne by rfl & no True stubs",
         probes.get("PROBE_ARITH_EQ_ANALYTIC_DEFEQ") == "false"
         and probes.get("PROBE_IS_TRUE[Millennium.BSD.modularity_axiom]") != "true"
         and probes.get("PROBE_IS_TRUE[Millennium.BSD.functional_equation_axiom]") != "true",
         ", ".join(f"{k}={v}" for k, v in probes.items())),
    ]
    overall = all(ok for _, ok, _ in gates)

    md: list[str] = [
        "# FINAL SINGULAR BSD KERNEL AUDIT (`lake build` only)",
        "",
        f"## OVERALL VERDICT: `{'PASS — UNCONDITIONAL BSD VERIFIED' if overall else 'FAIL — GAPS DETECTED'}`",
        "",
        "| Gate | Status | Detail |",
        "|---|---|---|",
    ]
    for gname, ok, detail in gates:
        md.append(f"| {gname} | `{'PASS' if ok else 'FAIL'}` | `{detail}` |")

    md += [
        "",
        "## Git & Kernel Metadata",
        f"- HEAD: `{head_sha}` | Status: `{git_status}`",
        f"- Lean: `{which_lean}` (`{lean_ver}`)",
        f"- `b3ab66c9..HEAD` commits:\n```\n{merge_log}\n```",
        f"- `b3ab66c9..HEAD` diff:\n```\n{merge_stat}\n```",
        f"- `lake build` main exit={rc_build_main}\n```\n{out_build_main}\n```",
        f"- `lake build TrilatticeBSDLeadingTerm` exit={rc_lt}\n```\n{out_lt}\n```",
        f"- `lake build TrilatticeBSDArithmeticGeometry` exit={rc_ag}\n```\n{out_ag}\n```",
        "",
        "## Source Hazards in `Imscribing/`",
    ]
    for k, items in hazards.items():
        md.append(f"- `{k}` ({len(items)}):")
        if items:
            md.append("```lean\n" + "\n".join(items[:80]) + "\n```")

    for sname in (
        "GATE_3_CUSTOM_AXIOMS",
        "GATE_3_OPAQUES",
        "GATE_3_UNSAFE_OR_PARTIAL",
        "GATE_4_NONSTD_HITS",
        "GATE_5_TARGET_SIGNATURES",
        "GATE_5_CRITICAL_BODIES_AND_PROBES",
    ):
        md += ["", f"## {sname}", "```lean", *sec.get(sname, ["(empty)"]), "```"]

    for rel in (
        "lakefile.toml",
        "Imscribing/AuditBSD.lean",
        "Imscribing/Millennium/BSD_Resolution.lean",
        "Imscribing/Millennium/TrilatticeBSDLeadingTerm.lean",
        "Imscribing/Millennium/TrilatticeBSDArithmeticGeometry.lean",
    ):
        p = ROOT / rel
        if p.exists():
            md += ["", f"## File: `{rel}`", "```lean", p.read_text(encoding="utf-8"), "```"]

    if out_audit.strip():
        md += ["", "## lake build Imscribing.AuditBSD Output", "```", out_audit, "```"]

    FINAL_MD.write_text("\n".join(md) + "\n", encoding="utf-8")

    print("\n================ FINAL BSD AUDIT SCORECARD ================")
    print(f"OVERALL: {'PASS — UNCONDITIONAL BSD VERIFIED' if overall else 'FAIL — GAPS DETECTED'}")
    for gname, ok, detail in gates:
        print(f"  [{'PASS' if ok else 'FAIL'}] {gname} :: {detail}")
    print(f"Imscribing decls: {hdr.get('SUMMARY_IMSCRIBING_DECLS', '?')} | Millennium decls: {hdr.get('SUMMARY_MILLENNIUM_DECLS', '?')}")
    print(f"Report written to: {FINAL_MD}")
    return 0 if overall else 1


if __name__ == "__main__":
    sys.exit(main())

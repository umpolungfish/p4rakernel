#!/usr/bin/env python3
from fractions import Fraction
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path.cwd()
EMB = ROOT / "Imscribing" / "Millennium" / "SIC_D12_Embedding.lean"
BAK = ROOT / "Imscribing" / "Millennium" / "SIC_D12_Embedding.lean.pre_decide.bak"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

CERT_LIST_NAMES = [
    "qM0", "pmM0", "qM1", "pmM1", "qM3", "pmM3",
    "qM9", "pmM9", "qD5V", "pmD5V", "qS2H", "pmS2H",
]

RING_VEC_NAMES = [
    "M0", "M1", "M2", "M3", "M4", "M5", "M6", "M7", "M8", "M9", "M10", "M11",
    "C3W", "CM2", "CM4", "CM6", "CM7", "CM8", "CM10", "CM11",
    "OA5", "OB5", "REP1", "IMP1", "REP3", "IMP3", "REX31", "IMX31",
    "X15RA", "X15RB", "X15IA", "X15IB", "C2V", "S2V", "RHO",
    "IN15", "IN0V", "IN1V", "IN5V", "ID5V",
]

VALID_SUBSET = {
    "M0", "M1", "M3", "M9", "C3W", "CM2", "CM4", "CM6", "CM7", "CM8", "CM10", "CM11",
    "OA5", "OB5", "REP1", "IMP1", "REP3", "IMP3", "REX31", "IMX31",
    "X15RA", "X15RB", "X15IA", "X15IB", "RHO", "IN15", "IN0V", "IN1V", "IN5V", "ID5V",
}


def run(cmd: list[str], stdin_text: str | None = None, capture: bool = False) -> subprocess.CompletedProcess[str]:
    print(f"+ {' '.join(cmd)}", flush=True)
    proc = subprocess.run(cmd, cwd=ROOT, input=stdin_text, text=True, capture_output=capture)
    if capture:
        if proc.stdout:
            print(proc.stdout, end="")
        if proc.stderr:
            print(proc.stderr, end="", file=sys.stderr)
    if proc.returncode != 0:
        raise RuntimeError(f"Command failed ({proc.returncode}): {' '.join(cmd)}")
    return proc


def extract_cert_defs(src: str) -> dict[str, str]:
    lines = src.splitlines()
    out: dict[str, str] = {}
    i = 0
    while i < len(lines):
        line = lines[i]
        m = re.match(r"^def\s+(\S+)\s*:", line)
        if m and m.group(1) in CERT_LIST_NAMES:
            name = m.group(1)
            chunk = [line]
            i += 1
            while i < len(lines) and not re.match(r"^(def|theorem|lemma|private|section|end|/-!)\b", lines[i]) and lines[i].strip() != "":
                chunk.append(lines[i])
                i += 1
            out[name] = "\n".join(chunk)
            continue
        i += 1
    missing = [n for n in CERT_LIST_NAMES if n not in out]
    if missing:
        raise RuntimeError(f"Missing cert defs in {EMB}: {missing}")
    return out


def extract_ring_pairs() -> dict[str, str]:
    lean_script = [
        "import Imscribing.Millennium.SIC_D12_ExistenceRing",
        "open SIC.D12.ExistenceRing",
        "private def fmtPairs (xs : List ℚ) : String :=",
        '  "[" ++ String.intercalate ", " (xs.map fun q => s!"({q.num}, {q.den})") ++ "]"',
    ]
    for name in RING_VEC_NAMES:
        lean_script.append(f'#eval IO.println ("PAIRS:{name}=" ++ fmtPairs {name})')
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        cwd=ROOT,
        input="\n".join(lean_script) + "\n",
        text=True,
        capture_output=True,
    )
    if proc.returncode != 0:
        print(proc.stdout, end="")
        print(proc.stderr, end="", file=sys.stderr)
        raise RuntimeError("Failed to extract rational pairs from SIC_D12_ExistenceRing")
    pairs: dict[str, str] = {}
    for line in proc.stdout.splitlines():
        if line.startswith("PAIRS:"):
            k, v = line[len("PAIRS:"):].split("=", 1)
            pairs[k.strip()] = v.strip()
    missing = [n for n in RING_VEC_NAMES if n not in pairs]
    if missing:
        raise RuntimeError(f"Missing extracted pairs for: {missing}")
    return pairs


def rat_token_to_pair(tok: str) -> str:
    f = Fraction(tok.strip())
    return f"({f.numerator}, {f.denominator})"


def make_qd5v_pairs(cert_defs: dict[str, str]) -> tuple[str, str]:
    m_list = re.search(r"\[([^\]]+)\]", cert_defs["qD5V"], re.S)
    if not m_list:
        raise RuntimeError("Could not parse qD5V list")
    qd5vp = "[" + ", ".join(rat_token_to_pair(t) for t in m_list.group(1).split(",") if t.strip()) + "]"
    m_pm = re.search(r":=\s*(.+)$", cert_defs["pmD5V"], re.S)
    if not m_pm:
        raise RuntimeError("Could not parse pmD5V")
    pmd5vp = rat_token_to_pair(m_pm.group(1))
    return qd5vp, pmd5vp


def parse_axioms(output: str) -> dict[str, set[str]]:
    res: dict[str, set[str]] = {}
    pat = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]", re.S)
    for m in pat.finditer(output):
        res[m.group(1).strip()] = {a.strip() for a in m.group(2).split(",") if a.strip()}
    return res


def build_lean_source(cert_defs: dict[str, str], ring_pairs: dict[str, str], qd5vp: str, pmd5vp: str) -> str:
    cert_block = "\n".join(cert_defs[n] for n in CERT_LIST_NAMES)

    cert_ids = []
    for name in ["M0", "M1", "M3", "M9", "S2H"]:
        extra = ", S2V" if name == "S2H" else ""
        cert_ids.append(
            f"theorem cert_id_{name} : padd (pmul [-certMid, 1] q{name}) [pm{name}] = {name} := by\n"
            f"  simp only [padd, pmul, kscale, List.foldr_cons, List.foldr_nil, List.map_cons, List.map_nil,\n"
            f"    certMid, q{name}, pm{name}, {name}{extra}, List.cons.injEq, and_true]\n"
            f"  repeat constructor\n"
            f"  all_goals norm_num\n"
        )
    cert_margins = []
    for name in ["M0", "M1", "M3", "M9", "D5V", "S2H"]:
        cert_margins.append(
            f"theorem cert_margin_{name} :\n"
            f"    0 < pm{name} - certHw * ((q{name}.map (fun c => |c|)).foldr (fun c acc => c + certB * acc) 0) := by\n"
            f"  simp only [pm{name}, certHw, certB, q{name}, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]\n"
            f"  norm_num\n"
        )

    pair_defs = [f"private def {n}P : List (ℤ × ℕ) := {ring_pairs[n]}" for n in RING_VEC_NAMES]
    pair_defs.append(f"private def qD5VP : List (ℤ × ℕ) := {qd5vp}")
    pair_defs.append(f"private def pmD5VP : ℤ × ℕ := {pmd5vp}")

    pair_eqs = [
        f"private lemma {n}P_eq : {n}P.map (fun p => (p.1 : ℚ) / (p.2 : ℚ)) = {n} := by\n"
        f"  simp only [{n}P, {n}, List.map_cons, List.map_nil, List.cons.injEq, and_true]; repeat constructor\n"
        f"  all_goals norm_num"
        for n in RING_VEC_NAMES
    ]
    pair_eqs.append(
        "private lemma qD5VP_eq : qD5VP.map (fun p => (p.1 : ℚ) / (p.2 : ℚ)) = qD5V := by\n"
        "  simp only [qD5VP, qD5V, List.map_cons, List.map_nil, List.cons.injEq, and_true]; repeat constructor\n"
        "  all_goals norm_num"
    )
    pair_eqs.append(
        "private lemma pmD5VP_eq : (pmD5VP.1 : ℚ) / (pmD5VP.2 : ℚ) = pmD5V := by\n"
        "  simp only [pmD5VP, pmD5V]; norm_num"
    )

    z_defs = []
    for n in RING_VEC_NAMES:
        if n == "C2V":
            z_defs.append("private def C2HZ  : K16Z := div2Z (ofPairList C2VP)")
        elif n == "S2V":
            z_defs.append("private def S2HZ  : K16Z := div2Z (ofPairList S2VP)")
        else:
            z_defs.append(f"private def {n}Z : K16Z := ofPairList {n}P")

    z_valids = [f"private lemma {n}Z_valid : {n}Z.Valid := ofPairList_valid {n}P (by decide)" for n in RING_VEC_NAMES if n in VALID_SUBSET]
    z_valids.append("private lemma C2HZ_valid  : C2HZ.Valid  := div2Z_valid _ (ofPairList_valid C2VP (by decide))")
    z_valids.append("private lemma S2HZ_valid  : S2HZ.Valid  := div2Z_valid _ (ofPairList_valid S2VP (by decide))")

    z_evals = []
    for n in RING_VEC_NAMES:
        if n == "C2V":
            z_evals.append(
                "private lemma C2HZ_eval : evalK16Z g0C C2HZ = evalK16 g0C C2H := by\n"
                "  rw [C2HZ, evalK16Z_div2Z, evalK16Z_ofPairList C2VP (by decide), C2VP_eq, C2H, evalK16_kscale]\n"
                "  push_cast; ring"
            )
        elif n == "S2V":
            z_evals.append(
                "private lemma S2HZ_eval : evalK16Z g0C S2HZ = evalK16 g0C S2H := by\n"
                "  rw [S2HZ, evalK16Z_div2Z, evalK16Z_ofPairList S2VP (by decide), S2VP_eq, S2H, evalK16_kscale]\n"
                "  push_cast; ring"
            )
        else:
            z_evals.append(
                f"private lemma {n}Z_eval : evalK16Z g0C {n}Z = evalK16 g0C {n} := by "
                f"rw [{n}Z, evalK16Z_ofPairList {n}P (by decide), {n}P_eq]"
            )

    stratum_thms = "\n".join(f"private theorem stratumZ_{i} : checkStratumZ {i} = true := by decide +kernel" for i in range(12))
    stratum_cases = "\n".join(f"  · exact stratumZ_{i}" for i in range(12))

    parts = [
        PART_HEAD,
        cert_block,
        "\n".join(cert_ids),
        "\n".join(cert_margins),
        PART_MID1,
        "\n".join(pair_defs),
        "\n".join(pair_eqs),
        "\n".join(z_defs),
        "\n".join(z_valids),
        "\n".join(z_evals),
        PART_MID2,
        stratum_thms,
        PART_TAIL.replace("__STRATUM_CASES__", stratum_cases),
    ]
    return "\n\n".join(parts) + "\n"


PART_HEAD = r"""import Mathlib
import Imscribing.Millennium.SIC_D12_ExistenceRing
import Imscribing.Millennium.SIC_POVM_Stark

/-!
# SIC_D12_Embedding - the capstone

Exhibits a ring hom phi : R -> C and transfers the 143 overlap identities
from SIC_D12_ExistenceRing to IsSICPOVM 12 psi.
-/

namespace SIC.D12.Embedding

open SIC.D12.ExistenceRing
open Millennium.SIC_POVM_Stark

noncomputable section

/-! ## 0. K16 evaluation (Horner, constant-first) -/

def evalK16 (g : ℂ) : List ℚ → ℂ
  | [] => 0
  | x :: xs => (x : ℂ) + g * evalK16 g xs

@[simp] lemma evalK16_nil (g : ℂ) : evalK16 g [] = 0 := rfl

@[simp] lemma evalK16_cons (g : ℂ) (c : ℚ) (cs : List ℚ) :
    evalK16 g (c :: cs) = (c : ℂ) + g * evalK16 g cs := rfl

lemma evalK16_append (g : ℂ) (xs ys : List ℚ) :
    evalK16 g (xs ++ ys) = evalK16 g xs + g ^ xs.length * evalK16 g ys := by
  induction' xs with a as ih generalizing ys
  · simp [evalK16]
  · simp [evalK16_cons, ih, add_assoc, mul_add, add_mul]; ring

/-! ## 1. The K16 real root via IVT -/

def k16Poly : Polynomial ℝ :=
  Polynomial.monomial 16 (1 : ℝ) + Polynomial.monomial 14 (-10 : ℝ) +
  Polynomial.monomial 12 (40 : ℝ) + Polynomial.monomial 10 (-90 : ℝ) +
  Polynomial.monomial 8 (126 : ℝ) + Polynomial.monomial 6 (-96 : ℝ) +
  Polynomial.monomial 4 (25 : ℝ) + Polynomial.monomial 2 (2 : ℝ) +
  Polynomial.monomial 0 (1 : ℝ)

/-- Explicit polynomial form for numeric evaluation. -/
lemma k16_eval (x : ℝ) : k16Poly.eval x =
    x^16 - 10*x^14 + 40*x^12 - 90*x^10 + 126*x^8 - 96*x^6 + 25*x^4 + 2*x^2 + 1 := by
  simp only [k16Poly, Polynomial.eval_add, Polynomial.eval_monomial]; ring

def certLo : ℚ := -2008573054090/1000000000000
def certHi : ℚ := -2008573054089/1000000000000
def certMid : ℚ := -4017146108179/2000000000000
def certHw : ℚ := 1/2000000000000
def certB : ℚ := 201/100

lemma k16_eval_rat (q : ℚ) : k16Poly.eval ((q : ℚ) : ℝ) =
    ((q^16 - 10*q^14 + 40*q^12 - 90*q^10 + 126*q^8 - 96*q^6 + 25*q^4 + 2*q^2 + 1 : ℚ) : ℝ) := by
  rw [k16_eval]; push_cast; ring

private lemma k16_poly_pos_of_int (a : ℤ) (d : ℕ) (hd : 0 < d)
    (h : (0 : ℤ) < a^16 - 10*a^14*(d:ℤ)^2 + 40*a^12*(d:ℤ)^4 - 90*a^10*(d:ℤ)^6
        + 126*a^8*(d:ℤ)^8 - 96*a^6*(d:ℤ)^10 + 25*a^4*(d:ℤ)^12 + 2*a^2*(d:ℤ)^14 + (d:ℤ)^16) :
    (0 : ℚ) < ((a : ℚ) / d)^16 - 10*((a : ℚ) / d)^14 + 40*((a : ℚ) / d)^12 - 90*((a : ℚ) / d)^10
        + 126*((a : ℚ) / d)^8 - 96*((a : ℚ) / d)^6 + 25*((a : ℚ) / d)^4 + 2*((a : ℚ) / d)^2 + 1 := by
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hd16 : (0 : ℚ) < (d : ℚ) ^ 16 := by positivity
  rw [← mul_pos_iff_of_pos_right hd16]
  have hq : (0 : ℚ) < ((a^16 - 10*a^14*(d:ℤ)^2 + 40*a^12*(d:ℤ)^4 - 90*a^10*(d:ℤ)^6
      + 126*a^8*(d:ℤ)^8 - 96*a^6*(d:ℤ)^10 + 25*a^4*(d:ℤ)^12 + 2*a^2*(d:ℤ)^14 + (d:ℤ)^16 : ℤ) : ℚ) := by
    exact_mod_cast h
  have heq : (((a : ℚ) / d)^16 - 10*((a : ℚ) / d)^14 + 40*((a : ℚ) / d)^12 - 90*((a : ℚ) / d)^10
      + 126*((a : ℚ) / d)^8 - 96*((a : ℚ) / d)^6 + 25*((a : ℚ) / d)^4 + 2*((a : ℚ) / d)^2 + 1)
      * (d : ℚ) ^ 16 =
      ((a^16 - 10*a^14*(d:ℤ)^2 + 40*a^12*(d:ℤ)^4 - 90*a^10*(d:ℤ)^6
      + 126*a^8*(d:ℤ)^8 - 96*a^6*(d:ℤ)^10 + 25*a^4*(d:ℤ)^12 + 2*a^2*(d:ℤ)^14 + (d:ℤ)^16 : ℤ) : ℚ) := by
    push_cast; field_simp [hd0]
  rw [heq]
  exact hq

private lemma k16_poly_neg_of_int (a : ℤ) (d : ℕ) (hd : 0 < d)
    (h : a^16 - 10*a^14*(d:ℤ)^2 + 40*a^12*(d:ℤ)^4 - 90*a^10*(d:ℤ)^6
        + 126*a^8*(d:ℤ)^8 - 96*a^6*(d:ℤ)^10 + 25*a^4*(d:ℤ)^12 + 2*a^2*(d:ℤ)^14 + (d:ℤ)^16 < (0 : ℤ)) :
    ((a : ℚ) / d)^16 - 10*((a : ℚ) / d)^14 + 40*((a : ℚ) / d)^12 - 90*((a : ℚ) / d)^10
        + 126*((a : ℚ) / d)^8 - 96*((a : ℚ) / d)^6 + 25*((a : ℚ) / d)^4 + 2*((a : ℚ) / d)^2 + 1 < (0 : ℚ) := by
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hd16 : (0 : ℚ) < (d : ℚ) ^ 16 := by positivity
  have hq : (((a^16 - 10*a^14*(d:ℤ)^2 + 40*a^12*(d:ℤ)^4 - 90*a^10*(d:ℤ)^6
      + 126*a^8*(d:ℤ)^8 - 96*a^6*(d:ℤ)^10 + 25*a^4*(d:ℤ)^12 + 2*a^2*(d:ℤ)^14 + (d:ℤ)^16 : ℤ) : ℚ)) < 0 := by
    exact_mod_cast h
  have heq : (((a : ℚ) / d)^16 - 10*((a : ℚ) / d)^14 + 40*((a : ℚ) / d)^12 - 90*((a : ℚ) / d)^10
      + 126*((a : ℚ) / d)^8 - 96*((a : ℚ) / d)^6 + 25*((a : ℚ) / d)^4 + 2*((a : ℚ) / d)^2 + 1)
      * (d : ℚ) ^ 16 =
      ((a^16 - 10*a^14*(d:ℤ)^2 + 40*a^12*(d:ℤ)^4 - 90*a^10*(d:ℤ)^6
      + 126*a^8*(d:ℤ)^8 - 96*a^6*(d:ℤ)^10 + 25*a^4*(d:ℤ)^12 + 2*a^2*(d:ℤ)^14 + (d:ℤ)^16 : ℤ) : ℚ) := by
    push_cast; field_simp [hd0]
  by_contra hge
  have hle : 0 ≤ (((a : ℚ) / d)^16 - 10*((a : ℚ) / d)^14 + 40*((a : ℚ) / d)^12 - 90*((a : ℚ) / d)^10
      + 126*((a : ℚ) / d)^8 - 96*((a : ℚ) / d)^6 + 25*((a : ℚ) / d)^4 + 2*((a : ℚ) / d)^2 + 1) :=
    not_lt.mp hge
  have hm := mul_nonneg hle hd16.le
  linarith

theorem cert_k16_lo : (0:ℚ) < certLo^16 - 10*certLo^14 + 40*certLo^12 - 90*certLo^10
    + 126*certLo^8 - 96*certLo^6 + 25*certLo^4 + 2*certLo^2 + 1 := by
  rw [show certLo = (-200857305409 : ℚ) / 100000000000 by norm_num [certLo]]
  exact k16_poly_pos_of_int (-200857305409) 100000000000 (by norm_num) (by norm_num)

theorem cert_k16_hi : (certHi^16 - 10*certHi^14 + 40*certHi^12 - 90*certHi^10
    + 126*certHi^8 - 96*certHi^6 + 25*certHi^4 + 2*certHi^2 + 1 : ℚ) < 0 := by
  rw [show certHi = (-2008573054089 : ℚ) / 1000000000000 by norm_num [certHi]]
  exact k16_poly_neg_of_int (-2008573054089) 1000000000000 (by norm_num) (by norm_num)

lemma poly_at_lb : k16Poly.eval ((certLo : ℚ) : ℝ) > 0 := by
  rw [k16_eval_rat]; exact_mod_cast cert_k16_lo

lemma poly_at_ub : k16Poly.eval ((certHi : ℚ) : ℝ) < 0 := by
  rw [k16_eval_rat]; exact_mod_cast cert_k16_hi

lemma exists_root : ∃ g : ℝ, ((certLo:ℚ):ℝ) < g ∧ g < ((certHi:ℚ):ℝ) ∧ k16Poly.eval g = 0 := by
  have h0 : k16Poly.eval ((certLo:ℚ):ℝ) > 0 := poly_at_lb
  have h1 : k16Poly.eval ((certHi:ℚ):ℝ) < 0 := poly_at_ub
  have hab : ((certLo:ℚ):ℝ) ≤ ((certHi:ℚ):ℝ) := by
    have h : certLo ≤ certHi := by norm_num [certLo, certHi]
    exact_mod_cast h
  have hc : ContinuousOn k16Poly.eval (Set.Icc ((certLo:ℚ):ℝ) ((certHi:ℚ):ℝ)) :=
    k16Poly.continuous.continuousOn
  have hs : Set.Icc (k16Poly.eval ((certHi:ℚ):ℝ)) (k16Poly.eval ((certLo:ℚ):ℝ)) ⊆
      k16Poly.eval '' Set.Icc ((certLo:ℚ):ℝ) ((certHi:ℚ):ℝ) := intermediate_value_Icc' hab hc
  have hm : (0 : ℝ) ∈
      Set.Icc (k16Poly.eval ((certHi:ℚ):ℝ)) (k16Poly.eval ((certLo:ℚ):ℝ)) := by
    rw [Set.mem_Icc]; constructor <;> linarith
  have him : (0 : ℝ) ∈ k16Poly.eval '' Set.Icc ((certLo:ℚ):ℝ) ((certHi:ℚ):ℝ) := hs hm
  rcases him with ⟨g, hg, hgv⟩
  have hgl : g ≠ ((certLo:ℚ):ℝ) := by rintro rfl; linarith
  have hgu : g ≠ ((certHi:ℚ):ℝ) := by rintro rfl; linarith
  obtain ⟨hge, hle⟩ := Set.mem_Icc.mp hg
  refine ⟨g, lt_of_le_of_ne hge (fun h => hgl h.symm),
    lt_of_le_of_ne hle hgu, hgv⟩

noncomputable def g0 : ℝ := Classical.choose exists_root
lemma g0_lb : ((certLo:ℚ):ℝ) < g0 := (Classical.choose_spec exists_root).1
lemma g0_ub : g0 < ((certHi:ℚ):ℝ) := (Classical.choose_spec exists_root).2.1
lemma g0_neg : g0 < 0 := by
  have h := g0_ub
  have h2 : certHi < 0 := by norm_num [certHi]
  have h3 : ((certHi:ℚ):ℝ) < 0 := by exact_mod_cast h2
  linarith
lemma g0_root : k16Poly.eval g0 = 0 := (Classical.choose_spec exists_root).2.2

lemma g0_near_mid : |g0 - ((certMid : ℚ) : ℝ)| ≤ ((certHw : ℚ) : ℝ) := by
  have h1 : certLo = certMid - certHw := by norm_num [certLo, certMid, certHw]
  have h2 : certHi = certMid + certHw := by norm_num [certHi, certMid, certHw]
  have hlo := g0_lb; have hhi := g0_ub
  rw [h1] at hlo; rw [h2] at hhi
  push_cast at hlo hhi
  rw [abs_le]; constructor <;> linarith

lemma g0_abs_le : |g0| ≤ ((certB : ℚ) : ℝ) := by
  have h1 : -certB ≤ certLo := by norm_num [certB, certLo]
  have h2 : certHi ≤ certB := by norm_num [certHi, certB]
  have hlo := g0_lb; have hhi := g0_ub
  have h1' : ((-certB : ℚ) : ℝ) ≤ ((certLo:ℚ):ℝ) := by exact_mod_cast h1
  have h2' : ((certHi:ℚ):ℝ) ≤ ((certB:ℚ):ℝ) := by exact_mod_cast h2
  push_cast at h1'
  rw [abs_le]; constructor <;> linarith"""


PART_MID1 = r"""def g0C : ℂ := (g0 : ℂ)

/-! ## 2. Highest-first evaluation and reduceGo -/

def evalK16Hi (g : ℂ) (xs : List ℚ) : ℂ := evalK16 g xs.reverse

lemma evalK16Hi_nil (g : ℂ) : evalK16Hi g [] = 0 := by simp [evalK16Hi]

lemma evalK16Hi_cons (g : ℂ) (c : ℚ) (rest : List ℚ) :
    evalK16Hi g (c :: rest) = (c : ℂ) * g ^ rest.length + evalK16Hi g rest := by
  calc
    evalK16Hi g (c :: rest) = evalK16 g ((c :: rest).reverse) := rfl
    _ = evalK16 g (rest.reverse ++ [c]) := by rw [List.reverse_cons]
    _ = evalK16 g (rest.reverse) + g ^ (rest.reverse.length) * evalK16 g [c] := by rw [evalK16_append]
    _ = evalK16 g (rest.reverse) + g ^ rest.length * ((c : ℂ) + g * 0) := by simp
    _ = evalK16 g (rest.reverse) + g ^ rest.length * (c : ℂ) := by ring
    _ = evalK16Hi g rest + g ^ rest.length * (c : ℂ) := by rfl
    _ = (c : ℂ) * g ^ rest.length + evalK16Hi g rest := by ring

lemma evalK16Hi_append (g : ℂ) (xs ys : List ℚ) :
    evalK16Hi g (xs ++ ys) = evalK16Hi g ys + g ^ ys.length * evalK16Hi g xs := by
  calc
    evalK16Hi g (xs ++ ys) = evalK16 g ((xs ++ ys).reverse) := rfl
    _ = evalK16 g (ys.reverse ++ xs.reverse) := by rw [List.reverse_append]
    _ = evalK16 g (ys.reverse) + g ^ (ys.reverse.length) * evalK16 g (xs.reverse) := by rw [evalK16_append]
    _ = evalK16 g (ys.reverse) + g ^ ys.length * evalK16 g (xs.reverse) := by simp
    _ = evalK16Hi g ys + g ^ ys.length * evalK16Hi g xs := rfl

lemma evalK16Hi_kscale (g : ℂ) (c : ℚ) (v : List ℚ) :
    evalK16Hi g (kscale c v) = (c : ℂ) * evalK16Hi g v := by
  induction' v with a v' ih
  · simp [kscale, evalK16Hi_nil]
  · have hk : kscale c (a :: v') = (c * a) :: kscale c v' := by simp [kscale]
    have hlen : (kscale c v').length = v'.length := by simp [kscale]
    rw [hk, evalK16Hi_cons, evalK16Hi_cons, ih, hlen]
    push_cast; ring

def k16RedVec : List ℚ := [0, -10, 0, 40, 0, -90, 0, 126, 0, -96, 0, 25, 0, 2, 0, 1]

lemma k16RedVec_length : k16RedVec.length = 16 := rfl

lemma evalK16Hi_redVec_val : evalK16Hi g0C k16RedVec =
    (1 : ℂ) + 2*(g0C : ℂ)^2 + 25*(g0C : ℂ)^4 - 96*(g0C : ℂ)^6 + 126*(g0C : ℂ)^8
    - 90*(g0C : ℂ)^10 + 40*(g0C : ℂ)^12 - 10*(g0C : ℂ)^14 := by
  have hrev : k16RedVec.reverse =
      [1, 0, 2, 0, 25, 0, -96, 0, 126, 0, -90, 0, 40, 0, -10, 0] := by
    unfold k16RedVec; rfl
  unfold evalK16Hi
  rw [hrev]
  simp only [evalK16_cons, evalK16_nil]
  push_cast
  ring

lemma g0C_pow16_add_redVec : (g0C : ℂ) ^ 16 + evalK16Hi g0C k16RedVec = 0 := by
  rw [evalK16Hi_redVec_val]
  have hp : k16Poly.eval g0 = 0 := g0_root
  have hp_explicit : k16Poly.eval g0 =
      g0^16 - 10*g0^14 + 40*g0^12 - 90*g0^10
      + 126*g0^8 - 96*g0^6 + 25*g0^4 + 2*g0^2 + 1 := by
    simp only [k16Poly, Polynomial.eval_add, Polynomial.eval_monomial]
    ring
  rw [hp_explicit] at hp
  have hpC : (g0C : ℂ)^16 - 10*(g0C : ℂ)^14 + 40*(g0C : ℂ)^12 - 90*(g0C : ℂ)^10
      + 126*(g0C : ℂ)^8 - 96*(g0C : ℂ)^6 + 25*(g0C : ℂ)^4 + 2*(g0C : ℂ)^2 + 1 = 0 := by
    unfold g0C; exact_mod_cast hp
  linear_combination hpC

lemma g0C_pow16_eq : (g0C : ℂ) ^ 16 = -evalK16Hi g0C k16RedVec := by
  have h := g0C_pow16_add_redVec
  linear_combination h

lemma subHead_length (xs ys : List ℚ) : (subHead xs ys).length = xs.length := by
  induction' xs with x xs' ih generalizing ys
  · cases ys <;> rfl
  · cases' ys with y ys'
    · rfl
    · simp only [subHead, List.length_cons, ih]

lemma evalK16Hi_subHead_eqlen (g : ℂ) (xs ys : List ℚ) (h : xs.length = ys.length) :
    evalK16Hi g (subHead xs ys) = evalK16Hi g xs - evalK16Hi g ys := by
  induction' xs with x xs' ih generalizing ys
  · cases' ys with y ys'
    · simp [subHead, evalK16Hi_nil]
    · simp at h
  · cases' ys with y ys'
    · simp at h
    · have hlen : xs'.length = ys'.length := by simpa using h
      show evalK16Hi g ((x - y) :: subHead xs' ys')
         = evalK16Hi g (x :: xs') - evalK16Hi g (y :: ys')
      rw [evalK16Hi_cons, subHead_length, evalK16Hi_cons, evalK16Hi_cons,
          ih ys' hlen, hlen]
      push_cast; ring

lemma subHead_append_eqlen (xs ys zs : List ℚ) (h : xs.length = zs.length) :
    subHead (xs ++ ys) zs = (subHead xs zs) ++ ys := by
  induction' xs with x xs' ih generalizing ys zs
  · cases' zs with z zs'
    · simp [subHead]
    · simp at h
  · cases' zs with z zs'
    · simp at h
    · have hlen : xs'.length = zs'.length := by simpa using h
      simp only [List.cons_append, subHead, ih ys zs' hlen]

lemma reduceGo_step (c : ℚ) (rest : List ℚ) (h : rest.length ≥ 16) :
    evalK16Hi g0C (c :: rest) = evalK16Hi g0C (subHead rest (kscale c k16RedVec)) := by
  set a := rest.take 16
  set b := rest.drop 16
  have hsplit : rest = a ++ b := by simp [a, b]
  have hla : a.length = 16 := by simp [a, List.length_take_of_le h]
  have hlkv : (kscale c k16RedVec).length = 16 := by
    simp [kscale, k16RedVec_length]
  calc
    evalK16Hi g0C (c :: rest)
        = (c : ℂ) * (g0C : ℂ) ^ (a ++ b).length + evalK16Hi g0C (a ++ b) := by
      rw [hsplit, evalK16Hi_cons]
    _ = (c : ℂ) * (g0C : ℂ) ^ (16 + b.length) +
        (evalK16Hi g0C b + (g0C : ℂ) ^ b.length * evalK16Hi g0C a) := by
      simp [hla, evalK16Hi_append, add_comm, add_left_comm]
    _ = evalK16Hi g0C b + (g0C : ℂ) ^ b.length * evalK16Hi g0C a +
        (c : ℂ) * ((g0C : ℂ) ^ 16 * (g0C : ℂ) ^ b.length) := by ring
    _ = evalK16Hi g0C b + (g0C : ℂ) ^ b.length *
        (evalK16Hi g0C a + (c : ℂ) * (g0C : ℂ) ^ 16) := by ring
    _ = evalK16Hi g0C b + (g0C : ℂ) ^ b.length *
        (evalK16Hi g0C a - (c : ℂ) * evalK16Hi g0C k16RedVec) := by
      rw [g0C_pow16_eq]; ring
    _ = evalK16Hi g0C b + (g0C : ℂ) ^ b.length *
        evalK16Hi g0C (subHead a (kscale c k16RedVec)) := by
      rw [evalK16Hi_subHead_eqlen g0C a (kscale c k16RedVec) (by rw [hla, hlkv]),
          evalK16Hi_kscale]
    _ = evalK16Hi g0C ((subHead a (kscale c k16RedVec)) ++ b) := by rw [evalK16Hi_append]
    _ = evalK16Hi g0C (subHead (a ++ b) (kscale c k16RedVec)) := by
      rw [subHead_append_eqlen a b (kscale c k16RedVec) (by rw [hla, hlkv])]
    _ = evalK16Hi g0C (subHead rest (kscale c k16RedVec)) := by rw [hsplit]

lemma reduceGo_eval (fuel : ℕ) (xs : List ℚ) :
    evalK16Hi g0C (reduceGo fuel xs) = evalK16Hi g0C xs := by
  induction' fuel with k ih generalizing xs
  · rfl
  · unfold reduceGo
    split
    · rfl
    · cases' xs with c rest
      · rfl
      · rw [ih]
        have hlen : rest.length ≥ 16 := by
          have h_notle : ¬((c :: rest).length ≤ 16) := by assumption
          simp only [List.length_cons] at h_notle
          omega
        exact (reduceGo_step c rest hlen).symm

lemma evalK16_replicate_zero (g : ℂ) (n : ℕ) :
    evalK16 g (List.replicate n (0 : ℚ)) = 0 := by
  induction' n with k ih
  · simp [evalK16]
  · rw [List.replicate_succ, evalK16_cons, ih]; simp

lemma evalK16_padZeros (g : ℂ) (v : List ℚ) (n : ℕ) :
    evalK16 g (v ++ List.replicate n (0 : ℚ)) = evalK16 g v := by
  rw [evalK16_append, evalK16_replicate_zero]; simp

/-! ## 3. evalK16 is a ring hom at g0C -/

lemma evalK16_padd (g : ℂ) (v w : List ℚ) :
    evalK16 g (padd v w) = evalK16 g v + evalK16 g w := by
  induction' v with a v' ih generalizing w
  · unfold padd; cases w <;> simp [evalK16]
  · cases' w with b w'
    · unfold padd; simp [evalK16]
    · unfold padd; simp [evalK16, ih w']; ring

lemma evalK16_kscale (g : ℂ) (c : ℚ) (v : List ℚ) :
    evalK16 g (kscale c v) = (c : ℂ) * evalK16 g v := by
  induction' v with a v' ih
  · simp [kscale, evalK16]
  · calc
      evalK16 g (kscale c (a :: v'))
          = evalK16 g ((a :: v').map (c * ·)) := rfl
      _ = evalK16 g ((c * a) :: v'.map (c * ·)) := by simp [List.map_cons]
      _ = ((c * a : ℚ) : ℂ) + g * evalK16 g (v'.map (c * ·)) := by simp [evalK16]
      _ = ((c : ℂ) * (a : ℂ)) + g * evalK16 g (v'.map (c * ·)) := by push_cast; rfl
      _ = ((c : ℂ) * (a : ℂ)) + g * evalK16 g (kscale c v') := by simp [kscale]
      _ = (c : ℂ) * (a : ℂ) + g * ((c : ℂ) * evalK16 g v') := by rw [ih]
      _ = (c : ℂ) * ((a : ℂ) + g * evalK16 g v') := by ring
      _ = (c : ℂ) * evalK16 g (a :: v') := by simp [evalK16]

lemma evalK16_pmul (g : ℂ) (v w : List ℚ) :
    evalK16 g (pmul v w) = evalK16 g v * evalK16 g w := by
  induction' v with a v' ih generalizing w
  · unfold pmul; simp [evalK16]
  · calc
      evalK16 g (pmul (a :: v') w)
          = evalK16 g (padd (kscale a w) (0 :: pmul v' w)) := by
            unfold pmul; simp [List.foldr]
      _ = evalK16 g (kscale a w) + evalK16 g (0 :: pmul v' w) := by rw [evalK16_padd]
      _ = evalK16 g (kscale a w) + g * evalK16 g (pmul v' w) := by simp [evalK16]
      _ = evalK16 g (kscale a w) + g * (evalK16 g v' * evalK16 g w) := by rw [ih w]
      _ = ((a : ℂ) * evalK16 g w) + g * (evalK16 g v' * evalK16 g w) := by rw [evalK16_kscale]
      _ = ((a : ℂ) + g * evalK16 g v') * evalK16 g w := by ring
      _ = evalK16 g (a :: v') * evalK16 g w := by simp [evalK16]

theorem evalK16_kadd (v w : K16) :
    evalK16 g0C (kadd v w) = evalK16 g0C v + evalK16 g0C w := by
  unfold kadd; exact evalK16_padd g0C v w

theorem evalK16_kmul (v w : K16) :
    evalK16 g0C (kmul v w) = evalK16 g0C v * evalK16 g0C w := by
  unfold kmul
  rw [evalK16_padZeros g0C ((reduceGo 31 (pmul v w).reverse).reverse)
    (16 - ((reduceGo 31 (pmul v w).reverse).reverse).length)]
  calc
    evalK16 g0C ((reduceGo 31 (pmul v w).reverse).reverse)
        = evalK16Hi g0C (reduceGo 31 (pmul v w).reverse) := by simp [evalK16Hi]
    _ = evalK16Hi g0C (pmul v w).reverse := by rw [reduceGo_eval]
    _ = evalK16 g0C (pmul v w) := by simp [evalK16Hi]
    _ = evalK16 g0C v * evalK16 g0C w := by rw [evalK16_pmul]

/-! ## 3b. Reality at the real point g0C -/

@[simp] lemma star_g0C : star g0C = g0C := by
  unfold g0C; exact Complex.conj_ofReal g0

lemma star_evalK16 (v : List ℚ) : star (evalK16 g0C v) = evalK16 g0C v := by
  induction' v with a v' ih
  · simp [evalK16]
  · rw [evalK16_cons, star_add, star_mul', star_g0C, ih]
    simp

lemma evalK16_im_zero (v : List ℚ) : (evalK16 g0C v).im = 0 := by
  have h := star_evalK16 v
  rwa [Complex.star_def, Complex.conj_eq_iff_im] at h

noncomputable def evalR (v : K16) : ℝ := (evalK16 g0C v).re

@[simp] lemma evalR_ofReal (v : K16) : ((evalR v : ℝ) : ℂ) = evalK16 g0C v := by
  apply Complex.ext
  · simp [evalR]
  · simp [evalR, evalK16_im_zero v]

/-! ## 3c. Rational Horner bridges and the divided-difference positivity scheme -/

def evalQQ (x : ℚ) (v : List ℚ) : ℚ := v.foldr (fun c acc => c + x * acc) 0

noncomputable def evalQR (x : ℝ) (v : List ℚ) : ℝ := v.foldr (fun c acc => (c : ℝ) + x * acc) 0

@[simp] lemma evalQR_nil (x : ℝ) : evalQR x [] = 0 := rfl
@[simp] lemma evalQR_cons (x : ℝ) (c : ℚ) (cs : List ℚ) :
    evalQR x (c :: cs) = (c : ℝ) + x * evalQR x cs := rfl

lemma evalK16_ofReal (x : ℝ) (v : List ℚ) :
    evalK16 ((x : ℝ) : ℂ) v = ((evalQR x v : ℝ) : ℂ) := by
  induction' v with c cs ih
  · simp [evalK16]
  · rw [evalK16_cons, evalQR_cons, ih]; push_cast; ring

lemma evalR_eq_evalQR (v : K16) : evalR v = evalQR g0 v := by
  unfold evalR g0C
  rw [evalK16_ofReal g0 v, Complex.ofReal_re]

lemma evalQR_padd (x : ℝ) (v w : List ℚ) :
    evalQR x (padd v w) = evalQR x v + evalQR x w := by
  induction' v with a v' ih generalizing w
  · cases w <;> simp [padd]
  · cases' w with b w'
    · simp [padd]
    · show evalQR x ((a + b) :: padd v' w') = _
      rw [evalQR_cons, ih w', evalQR_cons, evalQR_cons]
      push_cast; ring

lemma evalQR_kscale (x : ℝ) (c : ℚ) (v : List ℚ) :
    evalQR x (kscale c v) = (c : ℝ) * evalQR x v := by
  induction' v with a v' ih
  · simp [kscale]
  · show evalQR x ((c * a) :: kscale c v') = _
    rw [evalQR_cons, ih, evalQR_cons]
    push_cast; ring

lemma evalQR_pmul (x : ℝ) (v w : List ℚ) :
    evalQR x (pmul v w) = evalQR x v * evalQR x w := by
  induction' v with a v' ih generalizing w
  · simp [pmul]
  · have h : pmul (a :: v') w = padd (kscale a w) ((0:ℚ) :: pmul v' w) := by
      simp [pmul, List.foldr]
    rw [h, evalQR_padd, evalQR_kscale, evalQR_cons, ih, evalQR_cons]
    push_cast; ring

lemma evalQR_ratCast (q : ℚ) (v : List ℚ) :
    evalQR ((q : ℚ) : ℝ) v = ((evalQQ q v : ℚ) : ℝ) := by
  induction' v with c cs ih
  · simp [evalQQ, evalQR]
  · show (c : ℝ) + (q : ℝ) * evalQR ((q:ℚ):ℝ) cs = ((evalQQ q (c :: cs) : ℚ) : ℝ)
    rw [ih]
    show _ = ((c + q * evalQQ q cs : ℚ) : ℝ)
    push_cast; ring

lemma abs_evalQR_le (x B : ℝ) (hB : |x| ≤ B) (v : List ℚ) :
    |evalQR x v| ≤ evalQR B (v.map (fun c => |c|)) := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg x) hB
  induction' v with c cs ih
  · simp
  · simp only [List.map_cons, evalQR_cons]
    have h1 : |(c:ℝ) + x * evalQR x cs| ≤ |(c:ℝ)| + |x| * |evalQR x cs| :=
      le_trans (abs_add_le _ _) (by rw [abs_mul])
    have h2 : |x| * |evalQR x cs| ≤ B * evalQR B (cs.map (fun c => |c|)) :=
      mul_le_mul hB ih (abs_nonneg _) hB0
    have h3 : ((|c| : ℚ) : ℝ) = |(c:ℝ)| := Rat.cast_abs c
    linarith [h3.ge, h3.le]

private lemma cert_pos_of_eval {v : List ℚ} {q : List ℚ} {pm : ℚ}
    (hval : evalR v = (g0 - ((certMid:ℚ):ℝ)) * evalQR g0 q + ((pm:ℚ):ℝ))
    (hmargin : 0 < pm - certHw * evalQQ certB (q.map (fun c => |c|))) :
    0 < evalR v := by
  have hq : |evalQR g0 q| ≤ ((evalQQ certB (q.map (fun c => |c|)) : ℚ) : ℝ) := by
    have h := abs_evalQR_le g0 ((certB:ℚ):ℝ) g0_abs_le q
    rwa [evalQR_ratCast] at h
  have hprod : |(g0 - ((certMid:ℚ):ℝ)) * evalQR g0 q|
      ≤ ((certHw:ℚ):ℝ) * ((evalQQ certB (q.map (fun c => |c|)) : ℚ) : ℝ) := by
    rw [abs_mul]
    exact mul_le_mul g0_near_mid hq (abs_nonneg _) (le_trans (abs_nonneg _) g0_near_mid)
  have hlow := neg_abs_le ((g0 - ((certMid:ℚ):ℝ)) * evalQR g0 q)
  have hm : (0:ℝ) < ((pm:ℚ):ℝ)
      - ((certHw:ℚ):ℝ) * ((evalQQ certB (q.map (fun c => |c|)) : ℚ):ℝ) := by
    exact_mod_cast hmargin
  linarith

lemma cert_pos {v q : List ℚ} {pm : ℚ}
    (hid : padd (pmul [-certMid, 1] q) [pm] = v)
    (hmargin : 0 < pm - certHw * evalQQ certB (q.map (fun c => |c|))) :
    0 < evalR v := by
  have hlin : evalQR g0 [-certMid, (1:ℚ)] = g0 - ((certMid:ℚ):ℝ) := by
    show ((-certMid : ℚ):ℝ) + g0 * (((1:ℚ):ℝ) + g0 * 0) = _
    push_cast; ring
  have hpm : evalQR g0 [pm] = ((pm:ℚ):ℝ) := by
    show ((pm:ℚ):ℝ) + g0 * 0 = _
    ring
  have hval : evalR v = (g0 - ((certMid:ℚ):ℝ)) * evalQR g0 q + ((pm:ℚ):ℝ) := by
    rw [evalR_eq_evalQR, ← hid, evalQR_padd, evalQR_pmul, hlin, hpm]
  exact cert_pos_of_eval hval hmargin

lemma evalR_kadd (v w : K16) : evalR (kadd v w) = evalR v + evalR w := by
  unfold evalR; rw [evalK16_kadd, Complex.add_re]

lemma evalR_kmul (v w : K16) : evalR (kmul v w) = evalR v * evalR w := by
  unfold evalR; rw [evalK16_kmul, Complex.mul_re, evalK16_im_zero, evalK16_im_zero]
  ring

lemma evalR_kscale (c : ℚ) (v : K16) : evalR (kscale c v) = (c:ℝ) * evalR v := by
  unfold evalR; rw [evalK16_kscale, Complex.mul_re, evalK16_im_zero]
  simp

/-! ## 3d. Fast kernel-decidable integer-scaled ring `K16Z` -/

@[irreducible] private def gcdSafe : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | fuel + 1, a, b =>
    if a == 0 then b
    else gcdSafe fuel (b % a) a

private lemma gcdSafe_pos (fuel a b : ℕ) (hb : 0 < b) : 0 < gcdSafe fuel a b := by
  induction fuel generalizing a b with
  | zero => simp [gcdSafe]
  | succ k ih =>
    unfold gcdSafe
    split_ifs with ha
    · exact hb
    · have ha0 : a ≠ 0 := fun h => by simp [h] at ha
      exact ih (b % a) a (Nat.pos_of_ne_zero ha0)

private lemma gcdSafe_dvd (fuel a b : ℕ) :
    gcdSafe fuel a b ∣ a ∧ gcdSafe fuel a b ∣ b := by
  induction fuel generalizing a b with
  | zero => unfold gcdSafe; exact ⟨one_dvd a, one_dvd b⟩
  | succ k ih =>
    unfold gcdSafe
    split_ifs with ha
    · have ha0 : a = 0 := beq_iff_eq.mp ha
      subst ha0; exact ⟨dvd_zero b, dvd_refl b⟩
    · have ⟨hd1, hd2⟩ := ih (b % a) a
      refine ⟨hd2, ?_⟩
      have hdiv : b = a * (b / a) + b % a := (Nat.div_add_mod b a).symm
      conv_rhs => rw [hdiv]
      exact Nat.dvd_add (Nat.dvd_trans hd2 (Nat.dvd_mul_right a (b / a))) hd1

private structure E8 where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  c4 : ℤ
  c5 : ℤ
  c6 : ℤ
  c7 : ℤ
deriving DecidableEq

private def zeroE8 : E8 := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

private def isZeroE8 (e : E8) : Bool :=
  e.c0 == 0 && e.c1 == 0 && e.c2 == 0 && e.c3 == 0 &&
  e.c4 == 0 && e.c5 == 0 && e.c6 == 0 && e.c7 == 0

private def addE8 (a b : E8) : E8 :=
  ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3,
   a.c4 + b.c4, a.c5 + b.c5, a.c6 + b.c6, a.c7 + b.c7⟩

private def subE8 (a b : E8) : E8 :=
  ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3,
   a.c4 - b.c4, a.c5 - b.c5, a.c6 - b.c6, a.c7 - b.c7⟩

private def addScaleE8 (a : E8) (sa : ℤ) (b : E8) (sb : ℤ) : E8 :=
  ⟨sa * a.c0 + sb * b.c0, sa * a.c1 + sb * b.c1,
   sa * a.c2 + sb * b.c2, sa * a.c3 + sb * b.c3,
   sa * a.c4 + sb * b.c4, sa * a.c5 + sb * b.c5,
   sa * a.c6 + sb * b.c6, sa * a.c7 + sb * b.c7⟩

private def scaleE8 (c : ℤ) (a : E8) : E8 :=
  ⟨c * a.c0, c * a.c1, c * a.c2, c * a.c3,
   c * a.c4, c * a.c5, c * a.c6, c * a.c7⟩

private def shiftX8 (e : E8) : E8 :=
  ⟨-e.c7,
   e.c0 - 2 * e.c7,
   e.c1 - 25 * e.c7,
   e.c2 + 96 * e.c7,
   e.c3 - 126 * e.c7,
   e.c4 + 90 * e.c7,
   e.c5 - 40 * e.c7,
   e.c6 + 10 * e.c7⟩

private def mul8 (a b : E8) : E8 :=
  let p0  := a.c0 * b.c0
  let p1  := a.c0 * b.c1 + a.c1 * b.c0
  let p2  := a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0
  let p3  := a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0
  let p4  := a.c0 * b.c4 + a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1 + a.c4 * b.c0
  let p5  := a.c0 * b.c5 + a.c1 * b.c4 + a.c2 * b.c3 + a.c3 * b.c2 + a.c4 * b.c1 + a.c5 * b.c0
  let p6  := a.c0 * b.c6 + a.c1 * b.c5 + a.c2 * b.c4 + a.c3 * b.c3 + a.c4 * b.c2 + a.c5 * b.c1 + a.c6 * b.c0
  let p7  := a.c0 * b.c7 + a.c1 * b.c6 + a.c2 * b.c5 + a.c3 * b.c4 + a.c4 * b.c3 + a.c5 * b.c2 + a.c6 * b.c1 + a.c7 * b.c0
  let p8  := a.c1 * b.c7 + a.c2 * b.c6 + a.c3 * b.c5 + a.c4 * b.c4 + a.c5 * b.c3 + a.c6 * b.c2 + a.c7 * b.c1
  let p9  := a.c2 * b.c7 + a.c3 * b.c6 + a.c4 * b.c5 + a.c5 * b.c4 + a.c6 * b.c3 + a.c7 * b.c2
  let p10 := a.c3 * b.c7 + a.c4 * b.c6 + a.c5 * b.c5 + a.c6 * b.c4 + a.c7 * b.c3
  let p11 := a.c4 * b.c7 + a.c5 * b.c6 + a.c6 * b.c5 + a.c7 * b.c4
  let p12 := a.c5 * b.c7 + a.c6 * b.c6 + a.c7 * b.c5
  let p13 := a.c6 * b.c7 + a.c7 * b.c6
  let p14 := a.c7 * b.c7
  let lo  : E8 := ⟨p0, p1, p2, p3, p4, p5, p6, p7⟩
  let hi1 : E8 := ⟨0, p8, p9, p10, p11, p12, p13, p14⟩
  addE8 lo (shiftX8 (shiftX8 (shiftX8 (shiftX8 (shiftX8 (shiftX8 (shiftX8 hi1)))))))

private noncomputable def evalE8 (x : ℂ) (e : E8) : ℂ :=
  (e.c0 : ℂ) + x * ((e.c1 : ℂ) + x * ((e.c2 : ℂ) + x * ((e.c3 : ℂ) +
    x * ((e.c4 : ℂ) + x * ((e.c5 : ℂ) + x * ((e.c6 : ℂ) + x * (e.c7 : ℂ)))))))

private lemma evalE8_zero (x : ℂ) : evalE8 x zeroE8 = 0 := by
  simp [evalE8, zeroE8]

private lemma isZeroE8_sound (x : ℂ) (e : E8) (h : isZeroE8 e = true) :
    evalE8 x e = 0 := by
  simp only [isZeroE8, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  simp [evalE8, h0, h1, h2, h3, h4, h5, h6, h7]

private lemma evalE8_addE8 (x : ℂ) (a b : E8) :
    evalE8 x (addE8 a b) = evalE8 x a + evalE8 x b := by
  simp only [evalE8, addE8]; push_cast; ring

private lemma evalE8_subE8 (x : ℂ) (a b : E8) :
    evalE8 x (subE8 a b) = evalE8 x a - evalE8 x b := by
  simp only [evalE8, subE8]; push_cast; ring

private lemma evalE8_addScaleE8 (x : ℂ) (a : E8) (sa : ℤ) (b : E8) (sb : ℤ) :
    evalE8 x (addScaleE8 a sa b sb) = (sa : ℂ) * evalE8 x a + (sb : ℂ) * evalE8 x b := by
  simp only [evalE8, addScaleE8]; push_cast; ring

private lemma evalE8_scaleE8 (x : ℂ) (c : ℤ) (a : E8) :
    evalE8 x (scaleE8 c a) = (c : ℂ) * evalE8 x a := by
  simp only [evalE8, scaleE8]; push_cast; ring

private lemma g0C_sq_pow8 :
    ((g0C : ℂ) ^ 2) ^ 8 = 10 * ((g0C : ℂ) ^ 2) ^ 7 - 40 * ((g0C : ℂ) ^ 2) ^ 6
      + 90 * ((g0C : ℂ) ^ 2) ^ 5 - 126 * ((g0C : ℂ) ^ 2) ^ 4 + 96 * ((g0C : ℂ) ^ 2) ^ 3
      - 25 * ((g0C : ℂ) ^ 2) ^ 2 - 2 * ((g0C : ℂ) ^ 2) - 1 := by
  have h := g0C_pow16_add_redVec
  rw [evalK16Hi_redVec_val] at h
  linear_combination h

private lemma evalE8_shiftX8 (e : E8) :
    evalE8 (g0C ^ 2) (shiftX8 e) = g0C ^ 2 * evalE8 (g0C ^ 2) e := by
  simp only [evalE8, shiftX8]
  push_cast
  linear_combination -(e.c7 : ℂ) * g0C_sq_pow8

private lemma evalE8_mul8 (a b : E8) :
    evalE8 (g0C ^ 2) (mul8 a b) = evalE8 (g0C ^ 2) a * evalE8 (g0C ^ 2) b := by
  dsimp only [mul8]
  rw [evalE8_addE8]
  iterate 7 rw [evalE8_shiftX8]
  simp only [evalE8]
  push_cast
  ring

private structure K16Z where
  even : E8
  odd  : E8
  den  : ℕ
deriving DecidableEq

private structure K16Z.Valid (v : K16Z) : Prop where
  den_pos : 0 < v.den

private def zeroK16Z : K16Z := ⟨zeroE8, zeroE8, 1⟩
private def oneK16Z : K16Z := ⟨⟨1, 0, 0, 0, 0, 0, 0, 0⟩, zeroE8, 1⟩

private def isZeroKZ (v : K16Z) : Bool :=
  isZeroE8 v.even && isZeroE8 v.odd

private def isOneKZ (v : K16Z) : Bool :=
  v.den != 0 &&
  v.even.c0 == (v.den : ℤ) &&
  v.even.c1 == 0 && v.even.c2 == 0 && v.even.c3 == 0 &&
  v.even.c4 == 0 && v.even.c5 == 0 && v.even.c6 == 0 && v.even.c7 == 0 &&
  isZeroE8 v.odd

private def kscaleZ (c : ℤ) (v : K16Z) : K16Z :=
  { v with even := scaleE8 c v.even, odd := scaleE8 c v.odd }

private def div2Z (v : K16Z) : K16Z :=
  { v with den := 2 * v.den }

@[irreducible] private def kaddZ (x y : K16Z) : K16Z :=
  if x.den == y.den then
    { even := addE8 x.even y.even, odd := addE8 x.odd y.odd, den := x.den }
  else
    let g := gcdSafe 256 x.den y.den
    let sx := y.den / g
    let sy := x.den / g
    { even := addScaleE8 x.even (sx : ℤ) y.even (sy : ℤ)
      odd  := addScaleE8 x.odd  (sx : ℤ) y.odd  (sy : ℤ)
      den  := sx * x.den }

@[irreducible] private def kmulZ (a b : K16Z) : K16Z :=
  if (isZeroE8 a.even && isZeroE8 a.odd) || (isZeroE8 b.even && isZeroE8 b.odd) then
    zeroK16Z
  else if isOneKZ a then b
  else if isOneKZ b then a
  else if isZeroE8 a.odd && isZeroE8 b.odd then
    ⟨mul8 a.even b.even, zeroE8, a.den * b.den⟩
  else if isZeroE8 a.even && isZeroE8 b.even then
    ⟨shiftX8 (mul8 a.odd b.odd), zeroE8, a.den * b.den⟩
  else if isZeroE8 a.odd then
    ⟨mul8 a.even b.even, mul8 a.even b.odd, a.den * b.den⟩
  else if isZeroE8 b.odd then
    ⟨mul8 a.even b.even, mul8 a.odd b.even, a.den * b.den⟩
  else if isZeroE8 a.even then
    ⟨shiftX8 (mul8 a.odd b.odd), mul8 a.odd b.even, a.den * b.den⟩
  else if isZeroE8 b.even then
    ⟨shiftX8 (mul8 a.odd b.odd), mul8 a.even b.odd, a.den * b.den⟩
  else
    let pe := mul8 a.even b.even
    let po := mul8 a.odd b.odd
    let pm := mul8 (addE8 a.even a.odd) (addE8 b.even b.odd)
    ⟨addE8 pe (shiftX8 po), subE8 (subE8 pm pe) po, a.den * b.den⟩

@[irreducible] private def gcdAcc (g : ℕ) (z : ℤ) : ℕ :=
  if g ≤ 1 then g else if z = 0 then g else gcdSafe 256 z.natAbs g

@[irreducible] private def gcdE8 (g : ℕ) (e : E8) : ℕ :=
  let g1 := gcdAcc g  e.c0
  let g2 := gcdAcc g1 e.c1
  let g3 := gcdAcc g2 e.c2
  let g4 := gcdAcc g3 e.c3
  let g5 := gcdAcc g4 e.c4
  let g6 := gcdAcc g5 e.c5
  let g7 := gcdAcc g6 e.c6
  gcdAcc g7 e.c7

private def divE8 (e : E8) (g : ℤ) : E8 :=
  ⟨e.c0 / g, e.c1 / g, e.c2 / g, e.c3 / g,
   e.c4 / g, e.c5 / g, e.c6 / g, e.c7 / g⟩

@[irreducible] private def reduceDen (v : K16Z) : K16Z :=
  let g := gcdE8 (gcdE8 v.den v.even) v.odd
  if g ≤ 1 then v
  else { even := divE8 v.even (g : ℤ), odd := divE8 v.odd (g : ℤ), den := v.den / g }

private noncomputable def evalK16Z (g : ℂ) (v : K16Z) : ℂ :=
  ((v.den : ℂ)⁻¹) * (evalE8 (g ^ 2) v.even + g * evalE8 (g ^ 2) v.odd)

private lemma evalK16Z_zero (g : ℂ) : evalK16Z g zeroK16Z = 0 := by
  simp [evalK16Z, zeroK16Z, evalE8_zero]

private lemma isZeroKZ_sound (g : ℂ) (v : K16Z) (h : isZeroKZ v = true) :
    evalK16Z g v = 0 := by
  simp only [isZeroKZ, Bool.and_eq_true] at h
  simp only [evalK16Z, isZeroE8_sound _ _ h.1, isZeroE8_sound _ _ h.2, mul_zero, add_zero]

private lemma isOneKZ_sound (g : ℂ) (v : K16Z) (h : isOneKZ v = true) :
    evalK16Z g v = 1 := by
  simp only [isOneKZ, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hden, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, hodd⟩
  have hdnz : (v.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hden
  have hodd0 : evalE8 (g ^ 2) v.odd = 0 := isZeroE8_sound _ _ hodd
  rw [evalK16Z, hodd0]
  simp only [mul_zero, add_zero, evalE8]
  push_cast [h0, h1, h2, h3, h4, h5, h6, h7]
  simp only [mul_zero, add_zero]
  field_simp [hdnz]

private lemma zeroK16Z_valid : zeroK16Z.Valid := ⟨by simp [zeroK16Z]⟩
private lemma oneK16Z_valid : oneK16Z.Valid := ⟨by simp [oneK16Z]⟩

private lemma kscaleZ_valid (c : ℤ) (v : K16Z) (hv : v.Valid) : (kscaleZ c v).Valid := ⟨hv.den_pos⟩
private lemma div2Z_valid (v : K16Z) (hv : v.Valid) : (div2Z v).Valid := by
  refine ⟨?_⟩
  have hv' := hv.den_pos
  dsimp only [div2Z]
  omega

private lemma kaddZ_valid (x y : K16Z) (hx : x.Valid) (hy : y.Valid) : (kaddZ x y).Valid := by
  refine ⟨?_⟩
  have hx' := hx.den_pos
  have hy' := hy.den_pos
  unfold kaddZ
  split_ifs
  · exact hx'
  · set d := gcdSafe 256 x.den y.den
    have hd_pos : 0 < d := gcdSafe_pos 256 x.den y.den hy'
    have hg2 : d ∣ y.den := (gcdSafe_dvd 256 x.den y.den).2
    have hsx_pos : 0 < y.den / d := Nat.div_pos (Nat.le_of_dvd hy' hg2) hd_pos
    exact Nat.mul_pos hsx_pos hx'

private lemma kmulZ_valid (a b : K16Z) (ha : a.Valid) (hb : b.Valid) : (kmulZ a b).Valid := by
  have ha' := ha.den_pos
  have hb' := hb.den_pos
  unfold kmulZ
  split_ifs <;> first
    | exact zeroK16Z_valid
    | exact ha
    | exact hb
    | exact ⟨Nat.mul_pos ha' hb'⟩

private lemma evalK16Z_kscaleZ (g : ℂ) (c : ℤ) (v : K16Z) :
    evalK16Z g (kscaleZ c v) = (c : ℂ) * evalK16Z g v := by
  simp only [evalK16Z, kscaleZ, evalE8_scaleE8]
  ring

private lemma evalK16Z_div2Z (g : ℂ) (v : K16Z) :
    evalK16Z g (div2Z v) = (1 / 2 : ℂ) * evalK16Z g v := by
  simp only [evalK16Z, div2Z]
  rw [Nat.cast_mul, mul_inv]
  push_cast
  ring

private lemma evalK16Z_kaddZ (g : ℂ) (x y : K16Z) (hx : x.Valid) (hy : y.Valid) :
    evalK16Z g (kaddZ x y) = evalK16Z g x + evalK16Z g y := by
  have hx := hx.den_pos
  have hy := hy.den_pos
  unfold kaddZ
  split_ifs with heq
  · have hdeq : x.den = y.den := beq_iff_eq.mp heq
    simp only [evalK16Z, evalE8_addE8, hdeq]
    ring
  · set d := gcdSafe 256 x.den y.den
    have hd_pos : 0 < d := gcdSafe_pos 256 x.den y.den hy
    have hg1 : d ∣ x.den := (gcdSafe_dvd 256 x.den y.den).1
    have hg2 : d ∣ y.den := (gcdSafe_dvd 256 x.den y.den).2
    have hsx_pos : 0 < y.den / d := Nat.div_pos (Nat.le_of_dvd hy hg2) hd_pos
    have hsy_pos : 0 < x.den / d := Nat.div_pos (Nat.le_of_dvd hx hg1) hd_pos
    have hden_eq : (y.den / d) * x.den = (x.den / d) * y.den := by
      calc (y.den / d) * x.den
          = (y.den / d) * (d * (x.den / d)) := by rw [Nat.mul_div_cancel' hg1]
        _ = ((y.den / d) * d) * (x.den / d) := by ring
        _ = y.den * (x.den / d) := by rw [Nat.div_mul_cancel hg2]
        _ = (x.den / d) * y.den := Nat.mul_comm _ _
    have hx0 : (x.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hx.ne'
    have hy0 : (y.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
    have hsx0 : ((y.den / d : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hsx_pos.ne'
    have hden_eqC : ((y.den / d : ℕ) : ℂ) * (x.den : ℂ) = ((x.den / d : ℕ) : ℂ) * (y.den : ℂ) := by
      exact_mod_cast hden_eq
    simp only [evalK16Z, evalE8_addScaleE8, Nat.cast_mul]
    field_simp [hx0, hy0, hsx0]
    linear_combination -(evalE8 (g ^ 2) y.even + g * evalE8 (g ^ 2) y.odd) * hden_eqC

private lemma evalK16Z_kmulZ (a b : K16Z) (ha : a.Valid) (hb : b.Valid) :
    evalK16Z g0C (kmulZ a b) = evalK16Z g0C a * evalK16Z g0C b := by
  have ha := ha.den_pos
  have hb := hb.den_pos
  have ha0 : (a.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hb0 : (b.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  unfold kmulZ
  split_ifs with h0 ha1 hb1 h1 h2 h3 h4 h5 h6
  · simp only [Bool.or_eq_true, Bool.and_eq_true] at h0
    rw [evalK16Z_zero]
    rcases h0 with ⟨haE, haO⟩ | ⟨hbE, hbO⟩
    · have : evalK16Z g0C a = 0 := by
        simp [evalK16Z, isZeroE8_sound _ _ haE, isZeroE8_sound _ _ haO]
      rw [this, zero_mul]
    · have : evalK16Z g0C b = 0 := by
        simp [evalK16Z, isZeroE8_sound _ _ hbE, isZeroE8_sound _ _ hbO]
      rw [this, mul_zero]
  · rw [isOneKZ_sound g0C a ha1, one_mul]
  · rw [isOneKZ_sound g0C b hb1, mul_one]
  · simp only [Bool.and_eq_true] at h1
    simp only [evalK16Z, evalE8_mul8, evalE8_zero, isZeroE8_sound _ _ h1.1,
      isZeroE8_sound _ _ h1.2, Nat.cast_mul]
    field_simp [ha0, hb0]; try ring
  · simp only [Bool.and_eq_true] at h2
    simp only [evalK16Z, evalE8_shiftX8, evalE8_mul8, evalE8_zero,
      isZeroE8_sound _ _ h2.1, isZeroE8_sound _ _ h2.2, Nat.cast_mul]
    field_simp [ha0, hb0]; try ring
  · simp only [evalK16Z, evalE8_mul8, isZeroE8_sound _ _ h3, Nat.cast_mul]
    field_simp [ha0, hb0]; try ring
  · simp only [evalK16Z, evalE8_mul8, isZeroE8_sound _ _ h4, Nat.cast_mul]
    field_simp [ha0, hb0]; try ring
  · simp only [evalK16Z, evalE8_shiftX8, evalE8_mul8, isZeroE8_sound _ _ h5, Nat.cast_mul]
    field_simp [ha0, hb0]; try ring
  · simp only [evalK16Z, evalE8_shiftX8, evalE8_mul8, isZeroE8_sound _ _ h6, Nat.cast_mul]
    field_simp [ha0, hb0]; try ring
  · simp only [evalK16Z, evalE8_addE8, evalE8_subE8, evalE8_shiftX8, evalE8_mul8, Nat.cast_mul]
    field_simp [ha0, hb0]; try ring

private lemma gcdAcc_dvd_left (g : ℕ) (z : ℤ) : gcdAcc g z ∣ g := by
  unfold gcdAcc
  split_ifs
  · exact dvd_refl g
  · exact dvd_refl g
  · exact (gcdSafe_dvd 256 z.natAbs g).2

private lemma gcdAcc_dvd_right {g : ℕ} (hg : 0 < g) (z : ℤ) : gcdAcc g z ∣ z.natAbs := by
  unfold gcdAcc
  split_ifs with h1 h2
  · have : g = 1 := by omega
    subst this; exact one_dvd _
  · subst h2; simp
  · exact (gcdSafe_dvd 256 z.natAbs g).1

private lemma gcdAcc_pos {g : ℕ} (hg : 0 < g) (z : ℤ) : 0 < gcdAcc g z := by
  unfold gcdAcc
  split_ifs
  · exact hg
  · exact hg
  · exact gcdSafe_pos 256 z.natAbs g hg

private lemma gcdE8_dvd_init (g : ℕ) (e : E8) : gcdE8 g e ∣ g := by
  unfold gcdE8
  exact Nat.dvd_trans (gcdAcc_dvd_left _ _)
    (Nat.dvd_trans (gcdAcc_dvd_left _ _)
    (Nat.dvd_trans (gcdAcc_dvd_left _ _)
    (Nat.dvd_trans (gcdAcc_dvd_left _ _)
    (Nat.dvd_trans (gcdAcc_dvd_left _ _)
    (Nat.dvd_trans (gcdAcc_dvd_left _ _)
    (Nat.dvd_trans (gcdAcc_dvd_left _ _) (gcdAcc_dvd_left _ _)))))))

private lemma gcdE8_pos {g : ℕ} (hg : 0 < g) (e : E8) : 0 < gcdE8 g e := by
  unfold gcdE8
  exact gcdAcc_pos (gcdAcc_pos (gcdAcc_pos (gcdAcc_pos
    (gcdAcc_pos (gcdAcc_pos (gcdAcc_pos (gcdAcc_pos hg _) _) _) _) _) _) _) _

private lemma gcdE8_dvd_all {g : ℕ} (hg : 0 < g) (e : E8) :
    gcdE8 g e ∣ e.c0.natAbs ∧ gcdE8 g e ∣ e.c1.natAbs ∧
    gcdE8 g e ∣ e.c2.natAbs ∧ gcdE8 g e ∣ e.c3.natAbs ∧
    gcdE8 g e ∣ e.c4.natAbs ∧ gcdE8 g e ∣ e.c5.natAbs ∧
    gcdE8 g e ∣ e.c6.natAbs ∧ gcdE8 g e ∣ e.c7.natAbs := by
  unfold gcdE8
  set g1 := gcdAcc g  e.c0
  set g2 := gcdAcc g1 e.c1
  set g3 := gcdAcc g2 e.c2
  set g4 := gcdAcc g3 e.c3
  set g5 := gcdAcc g4 e.c4
  set g6 := gcdAcc g5 e.c5
  set g7 := gcdAcc g6 e.c6
  set g8 := gcdAcc g7 e.c7
  have h1p : 0 < g1 := gcdAcc_pos hg _
  have h2p : 0 < g2 := gcdAcc_pos h1p _
  have h3p : 0 < g3 := gcdAcc_pos h2p _
  have h4p : 0 < g4 := gcdAcc_pos h3p _
  have h5p : 0 < g5 := gcdAcc_pos h4p _
  have h6p : 0 < g6 := gcdAcc_pos h5p _
  have h7p : 0 < g7 := gcdAcc_pos h6p _
  have d87 : g8 ∣ g7 := gcdAcc_dvd_left _ _
  have d76 : g7 ∣ g6 := gcdAcc_dvd_left _ _
  have d65 : g6 ∣ g5 := gcdAcc_dvd_left _ _
  have d54 : g5 ∣ g4 := gcdAcc_dvd_left _ _
  have d43 : g4 ∣ g3 := gcdAcc_dvd_left _ _
  have d32 : g3 ∣ g2 := gcdAcc_dvd_left _ _
  have d21 : g2 ∣ g1 := gcdAcc_dvd_left _ _
  have d86 : g8 ∣ g6 := Nat.dvd_trans d87 d76
  have d85 : g8 ∣ g5 := Nat.dvd_trans d86 d65
  have d84 : g8 ∣ g4 := Nat.dvd_trans d85 d54
  have d83 : g8 ∣ g3 := Nat.dvd_trans d84 d43
  have d82 : g8 ∣ g2 := Nat.dvd_trans d83 d32
  have d81 : g8 ∣ g1 := Nat.dvd_trans d82 d21
  refine ⟨Nat.dvd_trans d81 (gcdAcc_dvd_right hg _),
          Nat.dvd_trans d82 (gcdAcc_dvd_right h1p _),
          Nat.dvd_trans d83 (gcdAcc_dvd_right h2p _),
          Nat.dvd_trans d84 (gcdAcc_dvd_right h3p _),
          Nat.dvd_trans d85 (gcdAcc_dvd_right h4p _),
          Nat.dvd_trans d86 (gcdAcc_dvd_right h5p _),
          Nat.dvd_trans d87 (gcdAcc_dvd_right h6p _),
          gcdAcc_dvd_right h7p _⟩

private lemma int_cast_ediv_mul {z : ℤ} {d : ℕ} (h : d ∣ z.natAbs) :
    ((z / (d : ℤ) : ℤ) : ℂ) * (d : ℂ) = (z : ℂ) := by
  have hd : (d : ℤ) ∣ z := by
    rcases h with ⟨k, hk⟩
    rcases Int.natAbs_eq z with hz | hz
    · rw [hz, hk]; exact ⟨(k : ℤ), by push_cast; rfl⟩
    · rw [hz, hk]; exact ⟨-(k : ℤ), by push_cast; ring⟩
  have heq : (z / (d : ℤ)) * (d : ℤ) = z := Int.ediv_mul_cancel hd
  exact_mod_cast heq

private lemma evalE8_divE8 (x : ℂ) (e : E8) {d : ℕ}
    (hd : d ∣ e.c0.natAbs ∧ d ∣ e.c1.natAbs ∧ d ∣ e.c2.natAbs ∧ d ∣ e.c3.natAbs ∧
          d ∣ e.c4.natAbs ∧ d ∣ e.c5.natAbs ∧ d ∣ e.c6.natAbs ∧ d ∣ e.c7.natAbs) :
    (d : ℂ) * evalE8 x (divE8 e (d : ℤ)) = evalE8 x e := by
  rcases hd with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  simp only [evalE8, divE8]
  have e0 := int_cast_ediv_mul h0
  have e1 := int_cast_ediv_mul h1
  have e2 := int_cast_ediv_mul h2
  have e3 := int_cast_ediv_mul h3
  have e4 := int_cast_ediv_mul h4
  have e5 := int_cast_ediv_mul h5
  have e6 := int_cast_ediv_mul h6
  have e7 := int_cast_ediv_mul h7
  linear_combination e0 + x * e1 + x^2 * e2 + x^3 * e3 + x^4 * e4 + x^5 * e5 + x^6 * e6 + x^7 * e7

private lemma reduceDen_valid (v : K16Z) (hv : v.Valid) : (reduceDen v).Valid := by
  refine ⟨?_⟩
  have hv' := hv.den_pos
  unfold reduceDen
  set g1 := gcdE8 v.den v.even
  set g  := gcdE8 g1 v.odd
  dsimp only
  split_ifs with h
  · exact hv'
  · have hg1_pos : 0 < g1 := gcdE8_pos hv' _
    have hg_pos  : 0 < g  := gcdE8_pos hg1_pos _
    have hg_dvd  : g ∣ v.den := Nat.dvd_trans (gcdE8_dvd_init _ _) (gcdE8_dvd_init _ _)
    exact Nat.div_pos (Nat.le_of_dvd hv' hg_dvd) hg_pos

private lemma evalK16Z_reduceDen (x : ℂ) (v : K16Z) (hv : v.Valid) :
    evalK16Z x (reduceDen v) = evalK16Z x v := by
  have hv := hv.den_pos
  unfold reduceDen
  set g1 := gcdE8 v.den v.even
  set g  := gcdE8 g1 v.odd
  dsimp only
  split_ifs with h
  · rfl
  · have hg1_pos : 0 < g1 := gcdE8_pos hv _
    have hg_pos  : 0 < g  := gcdE8_pos hg1_pos _
    have hg_g1   : g ∣ g1 := gcdE8_dvd_init _ _
    have hg_den  : g ∣ v.den := Nat.dvd_trans hg_g1 (gcdE8_dvd_init _ _)
    have hev1    := gcdE8_dvd_all hv v.even
    have hev : g ∣ v.even.c0.natAbs ∧ g ∣ v.even.c1.natAbs ∧ g ∣ v.even.c2.natAbs ∧
               g ∣ v.even.c3.natAbs ∧ g ∣ v.even.c4.natAbs ∧ g ∣ v.even.c5.natAbs ∧
               g ∣ v.even.c6.natAbs ∧ g ∣ v.even.c7.natAbs :=
      ⟨Nat.dvd_trans hg_g1 hev1.1, Nat.dvd_trans hg_g1 hev1.2.1,
       Nat.dvd_trans hg_g1 hev1.2.2.1, Nat.dvd_trans hg_g1 hev1.2.2.2.1,
       Nat.dvd_trans hg_g1 hev1.2.2.2.2.1, Nat.dvd_trans hg_g1 hev1.2.2.2.2.2.1,
       Nat.dvd_trans hg_g1 hev1.2.2.2.2.2.2.1, Nat.dvd_trans hg_g1 hev1.2.2.2.2.2.2.2⟩
    have hodd : g ∣ v.odd.c0.natAbs ∧ g ∣ v.odd.c1.natAbs ∧ g ∣ v.odd.c2.natAbs ∧
                g ∣ v.odd.c3.natAbs ∧ g ∣ v.odd.c4.natAbs ∧ g ∣ v.odd.c5.natAbs ∧
                g ∣ v.odd.c6.natAbs ∧ g ∣ v.odd.c7.natAbs := gcdE8_dvd_all hg1_pos v.odd
    have hden_pos : 0 < v.den / g := Nat.div_pos (Nat.le_of_dvd hv hg_den) hg_pos
    have hvd0 : (v.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hv.ne'
    have hnd0 : ((v.den / g : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hden_pos.ne'
    have hdm : ((v.den / g : ℕ) : ℂ) * (g : ℂ) = (v.den : ℂ) := by
      exact_mod_cast Nat.div_mul_cancel hg_den
    have he1 := evalE8_divE8 (x ^ 2) v.even hev
    have ho1 := evalE8_divE8 (x ^ 2) v.odd hodd
    simp only [evalK16Z]
    field_simp [hnd0, hvd0]
    rw [← hdm, ← he1, ← ho1]
    ring

private def singlePairK16Z (i : ℕ) (nd : ℤ × ℕ) : K16Z :=
  let n := nd.1
  let d := nd.2
  match i with
  | 0  => ⟨⟨n,0,0,0,0,0,0,0⟩, zeroE8, d⟩
  | 1  => ⟨zeroE8, ⟨n,0,0,0,0,0,0,0⟩, d⟩
  | 2  => ⟨⟨0,n,0,0,0,0,0,0⟩, zeroE8, d⟩
  | 3  => ⟨zeroE8, ⟨0,n,0,0,0,0,0,0⟩, d⟩
  | 4  => ⟨⟨0,0,n,0,0,0,0,0⟩, zeroE8, d⟩
  | 5  => ⟨zeroE8, ⟨0,0,n,0,0,0,0,0⟩, d⟩
  | 6  => ⟨⟨0,0,0,n,0,0,0,0⟩, zeroE8, d⟩
  | 7  => ⟨zeroE8, ⟨0,0,0,n,0,0,0,0⟩, d⟩
  | 8  => ⟨⟨0,0,0,0,n,0,0,0⟩, zeroE8, d⟩
  | 9  => ⟨zeroE8, ⟨0,0,0,0,n,0,0,0⟩, d⟩
  | 10 => ⟨⟨0,0,0,0,0,n,0,0⟩, zeroE8, d⟩
  | 11 => ⟨zeroE8, ⟨0,0,0,0,0,n,0,0⟩, d⟩
  | 12 => ⟨⟨0,0,0,0,0,0,n,0⟩, zeroE8, d⟩
  | 13 => ⟨zeroE8, ⟨0,0,0,0,0,0,n,0⟩, d⟩
  | 14 => ⟨⟨0,0,0,0,0,0,0,n⟩, zeroE8, d⟩
  | _  => ⟨zeroE8, ⟨0,0,0,0,0,0,0,n⟩, d⟩

private def ofPairListAux : ℕ → List (ℤ × ℕ) → K16Z
  | _, [] => zeroK16Z
  | i, p :: ps =>
    if p.1 == 0 then ofPairListAux (i + 1) ps
    else kaddZ (singlePairK16Z i p) (ofPairListAux (i + 1) ps)

@[irreducible] private def ofPairList (ps : List (ℤ × ℕ)) : K16Z := ofPairListAux 0 ps

private def pairsValid (ps : List (ℤ × ℕ)) : Bool :=
  ps.length ≤ 16 && ps.all fun p => decide (0 < p.2)

private lemma singlePairK16Z_valid (i : ℕ) (nd : ℤ × ℕ) (hd : 0 < nd.2) :
    (singlePairK16Z i nd).Valid := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    exact ⟨hd⟩

private lemma ofPairListAux_valid (i : ℕ) (ps : List (ℤ × ℕ)) (hps : ∀ p ∈ ps, 0 < p.2) :
    (ofPairListAux i ps).Valid := by
  induction ps generalizing i with
  | nil => simp only [ofPairListAux]; exact zeroK16Z_valid
  | cons p ps' ih =>
    simp only [ofPairListAux]
    split_ifs
    · exact ih (i + 1) (fun q hq => hps q (List.mem_cons_of_mem _ hq))
    · exact kaddZ_valid _ _ (singlePairK16Z_valid i p (hps p (by simp)))
        (ih (i + 1) (fun q hq => hps q (List.mem_cons_of_mem _ hq)))

private lemma pairsValid_spec {ps : List (ℤ × ℕ)} (h : pairsValid ps = true) :
    ps.length ≤ 16 ∧ ∀ p ∈ ps, 0 < p.2 := by
  simp only [pairsValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact h

private lemma ofPairList_valid (ps : List (ℤ × ℕ)) (h : pairsValid ps = true) :
    (ofPairList ps).Valid := by
  unfold ofPairList
  exact ofPairListAux_valid 0 ps (pairsValid_spec h).2

private lemma evalK16Z_singlePairK16Z (g : ℂ) (i : ℕ) (nd : ℤ × ℕ)
    (hi : i < 16) (hd : 0 < nd.2) :
    evalK16Z g (singlePairK16Z i nd) = (((nd.1 : ℚ) / (nd.2 : ℚ) : ℚ) : ℂ) * g ^ i := by
  have hdnz : (nd.2 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  interval_cases i <;>
    · simp only [singlePairK16Z, evalK16Z, evalE8, zeroE8]
      push_cast
      field_simp [hdnz]
      try ring

private lemma evalK16Z_ofPairListAux (i : ℕ) (ps : List (ℤ × ℕ))
    (hlen : i + ps.length ≤ 16) (hps : ∀ p ∈ ps, 0 < p.2) :
    evalK16Z g0C (ofPairListAux i ps) =
      g0C ^ i * evalK16 g0C (ps.map fun p => (p.1 : ℚ) / (p.2 : ℚ)) := by
  induction ps generalizing i with
  | nil => simp [ofPairListAux, evalK16Z_zero, evalK16_nil]
  | cons p ps' ih =>
    simp only [List.length_cons] at hlen
    have hi : i < 16 := by omega
    have hps' : ∀ q ∈ ps', 0 < q.2 := fun q hq => hps q (List.mem_cons_of_mem _ hq)
    have hrem : (i + 1) + ps'.length ≤ 16 := by omega
    simp only [ofPairListAux]
    split_ifs with hp0
    · have hpz : p.1 = 0 := beq_iff_eq.mp hp0
      rw [ih (i + 1) hrem hps', List.map_cons, evalK16_cons, hpz]
      simp; ring
    · rw [evalK16Z_kaddZ _ _ _ (singlePairK16Z_valid i p (hps p (by simp)))
            (ofPairListAux_valid (i + 1) ps' hps'),
          evalK16Z_singlePairK16Z g0C i p hi (hps p (by simp)),
          ih (i + 1) hrem hps', List.map_cons, evalK16_cons]
      ring

private lemma evalK16Z_ofPairList (ps : List (ℤ × ℕ)) (h : pairsValid ps = true) :
    evalK16Z g0C (ofPairList ps) = evalK16 g0C (ps.map fun p => (p.1 : ℚ) / (p.2 : ℚ)) := by
  unfold ofPairList
  have hs := pairsValid_spec h
  have h1 := evalK16Z_ofPairListAux 0 ps (by simpa using hs.1) hs.2
  simpa using h1

private def eqK16Z (a b : K16Z) : Bool :=
  a.den != 0 && b.den != 0 &&
  a.even.c0 * (b.den : ℤ) == b.even.c0 * (a.den : ℤ) &&
  a.even.c1 * (b.den : ℤ) == b.even.c1 * (a.den : ℤ) &&
  a.even.c2 * (b.den : ℤ) == b.even.c2 * (a.den : ℤ) &&
  a.even.c3 * (b.den : ℤ) == b.even.c3 * (a.den : ℤ) &&
  a.even.c4 * (b.den : ℤ) == b.even.c4 * (a.den : ℤ) &&
  a.even.c5 * (b.den : ℤ) == b.even.c5 * (a.den : ℤ) &&
  a.even.c6 * (b.den : ℤ) == b.even.c6 * (a.den : ℤ) &&
  a.even.c7 * (b.den : ℤ) == b.even.c7 * (a.den : ℤ) &&
  a.odd.c0  * (b.den : ℤ) == b.odd.c0  * (a.den : ℤ) &&
  a.odd.c1  * (b.den : ℤ) == b.odd.c1  * (a.den : ℤ) &&
  a.odd.c2  * (b.den : ℤ) == b.odd.c2  * (a.den : ℤ) &&
  a.odd.c3  * (b.den : ℤ) == b.odd.c3  * (a.den : ℤ) &&
  a.odd.c4  * (b.den : ℤ) == b.odd.c4  * (a.den : ℤ) &&
  a.odd.c5  * (b.den : ℤ) == b.odd.c5  * (a.den : ℤ) &&
  a.odd.c6  * (b.den : ℤ) == b.odd.c6  * (a.den : ℤ) &&
  a.odd.c7  * (b.den : ℤ) == b.odd.c7  * (a.den : ℤ)

private lemma eqK16Z_sound (g : ℂ) (a b : K16Z) (h : eqK16Z a b = true) :
    evalK16Z g a = evalK16Z g b := by
  simp only [eqK16Z, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha0, hb0⟩, he0⟩, he1⟩, he2⟩, he3⟩, he4⟩, he5⟩, he6⟩, he7⟩,
    ho0⟩, ho1⟩, ho2⟩, ho3⟩, ho4⟩, ho5⟩, ho6⟩, ho7⟩
  have haC : (a.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha0
  have hbC : (b.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
  have c_e0 : (a.even.c0 : ℂ) * (b.den : ℂ) = (b.even.c0 : ℂ) * (a.den : ℂ) := by exact_mod_cast he0
  have c_e1 : (a.even.c1 : ℂ) * (b.den : ℂ) = (b.even.c1 : ℂ) * (a.den : ℂ) := by exact_mod_cast he1
  have c_e2 : (a.even.c2 : ℂ) * (b.den : ℂ) = (b.even.c2 : ℂ) * (a.den : ℂ) := by exact_mod_cast he2
  have c_e3 : (a.even.c3 : ℂ) * (b.den : ℂ) = (b.even.c3 : ℂ) * (a.den : ℂ) := by exact_mod_cast he3
  have c_e4 : (a.even.c4 : ℂ) * (b.den : ℂ) = (b.even.c4 : ℂ) * (a.den : ℂ) := by exact_mod_cast he4
  have c_e5 : (a.even.c5 : ℂ) * (b.den : ℂ) = (b.even.c5 : ℂ) * (a.den : ℂ) := by exact_mod_cast he5
  have c_e6 : (a.even.c6 : ℂ) * (b.den : ℂ) = (b.even.c6 : ℂ) * (a.den : ℂ) := by exact_mod_cast he6
  have c_e7 : (a.even.c7 : ℂ) * (b.den : ℂ) = (b.even.c7 : ℂ) * (a.den : ℂ) := by exact_mod_cast he7
  have c_o0 : (a.odd.c0 : ℂ) * (b.den : ℂ) = (b.odd.c0 : ℂ) * (a.den : ℂ) := by exact_mod_cast ho0
  have c_o1 : (a.odd.c1 : ℂ) * (b.den : ℂ) = (b.odd.c1 : ℂ) * (a.den : ℂ) := by exact_mod_cast ho1
  have c_o2 : (a.odd.c2 : ℂ) * (b.den : ℂ) = (b.odd.c2 : ℂ) * (a.den : ℂ) := by exact_mod_cast ho2
  have c_o3 : (a.odd.c3 : ℂ) * (b.den : ℂ) = (b.odd.c3 : ℂ) * (a.den : ℂ) := by exact_mod_cast ho3
  have c_o4 : (a.odd.c4 : ℂ) * (b.den : ℂ) = (b.odd.c4 : ℂ) * (a.den : ℂ) := by exact_mod_cast ho4
  have c_o5 : (a.odd.c5 : ℂ) * (b.den : ℂ) = (b.odd.c5 : ℂ) * (a.den : ℂ) := by exact_mod_cast ho5
  have c_o6 : (a.odd.c6 : ℂ) * (b.den : ℂ) = (b.odd.c6 : ℂ) * (a.den : ℂ) := by exact_mod_cast ho6
  have c_o7 : (a.odd.c7 : ℂ) * (b.den : ℂ) = (b.odd.c7 : ℂ) * (a.den : ℂ) := by exact_mod_cast ho7
  simp only [evalK16Z, evalE8]
  field_simp [haC, hbC]
  linear_combination c_e0 + g^2 * c_e1 + g^4 * c_e2 + g^6 * c_e3 +
    g^8 * c_e4 + g^10 * c_e5 + g^12 * c_e6 + g^14 * c_e7 +
    g * (c_o0 + g^2 * c_o1 + g^4 * c_o2 + g^6 * c_o3 +
      g^8 * c_o4 + g^10 * c_o5 + g^12 * c_o6 + g^14 * c_o7)"""


PART_MID2 = r"""private theorem e2_unit_Z :
    isOneKZ (kaddZ (kmulZ C2HZ C2HZ) (kmulZ S2HZ S2HZ)) = true := by decide +kernel

private theorem D5V_cert_eq_Z :
    eqK16Z
      (kaddZ (kmulZ OA5Z OA5Z) (kscaleZ (-4) OB5Z))
      (kaddZ (kmulZ (ofPairList [(4017146108179, 2000000000000), (1, 1)]) (ofPairList qD5VP))
             (ofPairList [pmD5VP])) = true := by decide +kernel

/-! ## 4. Generator values in C -/

noncomputable def sVal (k : ℕ) : ℂ := ((Real.sqrt (evalR (covK k)) : ℝ) : ℂ)

@[simp] lemma star_sVal (k : ℕ) : star (sVal k) = sVal k := by
  simp [sVal, Complex.star_def, Complex.conj_ofReal]

def iVal : ℂ := Complex.I

noncomputable def oaR : ℝ := evalR OA5
noncomputable def obR : ℝ := evalR OB5

noncomputable def c5Val : ℂ := (((-oaR + Real.sqrt (oaR ^ 2 - 4 * obR)) / 2 : ℝ) : ℂ)

@[simp] lemma star_c5Val : star c5Val = c5Val := by
  simp [c5Val, Complex.star_def, Complex.conj_ofReal]

noncomputable def xE2 : ℝ := evalR C2H
noncomputable def yE2 : ℝ := evalR S2H

noncomputable def u1Val : ℂ :=
  ((Real.sqrt ((1 + xE2) / 2) : ℝ) : ℂ) + Complex.I * ((Real.sqrt ((1 - xE2) / 2) : ℝ) : ℂ)

lemma cover_modulus_nonneg : ∀ k, k < 4 → 0 ≤ evalR (covK k) := by
  intro k hk
  interval_cases k
  · exact le_of_lt (cert_pos cert_id_M0 cert_margin_M0)
  · exact le_of_lt (cert_pos cert_id_M1 cert_margin_M1)
  · exact le_of_lt (cert_pos cert_id_M3 cert_margin_M3)
  · exact le_of_lt (cert_pos cert_id_M9 cert_margin_M9)

lemma c5_discr_nonneg : 0 ≤ oaR ^ 2 - 4 * obR := by
  have hD : evalR D5V = oaR ^ 2 - 4 * obR := by
    show evalR (kadd (kmul OA5 OA5) (kscale (-4) OB5)) = _
    rw [evalR_kadd, evalR_kmul, evalR_kscale]
    unfold oaR obR
    push_cast; ring
  have hZ := eqK16Z_sound g0C _ _ D5V_cert_eq_Z
  have hL : evalK16Z g0C (kaddZ (kmulZ OA5Z OA5Z) (kscaleZ (-4) OB5Z)) = evalK16 g0C D5V := by
    rw [evalK16Z_kaddZ _ _ _ (kmulZ_valid _ _ OA5Z_valid OA5Z_valid) (kscaleZ_valid _ _ OB5Z_valid),
        evalK16Z_kmulZ _ _ OA5Z_valid OA5Z_valid, evalK16Z_kscaleZ, OA5Z_eval, OB5Z_eval]
    show _ = evalK16 g0C (kadd (kmul OA5 OA5) (kscale (-4) OB5))
    rw [evalK16_kadd, evalK16_kmul, evalK16_kscale]
    push_cast; ring
  have hlinP : ([(4017146108179, 2000000000000), (1, 1)] : List (ℤ × ℕ)).map
      (fun p => (p.1 : ℚ) / (p.2 : ℚ)) = [-certMid, 1] := by
    simp only [certMid, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    constructor <;> norm_num
  have hR : evalK16Z g0C
      (kaddZ (kmulZ (ofPairList [(4017146108179, 2000000000000), (1, 1)]) (ofPairList qD5VP))
             (ofPairList [pmD5VP])) =
      (((g0 - ((certMid:ℚ):ℝ)) * evalQR g0 qD5V + ((pmD5V:ℚ):ℝ) : ℝ) : ℂ) := by
    rw [evalK16Z_kaddZ _ _ _
          (kmulZ_valid _ _ (ofPairList_valid _ (by decide)) (ofPairList_valid _ (by decide)))
          (ofPairList_valid _ (by decide)),
        evalK16Z_kmulZ _ _ (ofPairList_valid _ (by decide)) (ofPairList_valid _ (by decide)),
        evalK16Z_ofPairList _ (by decide), evalK16Z_ofPairList _ (by decide),
        evalK16Z_ofPairList _ (by decide),
        hlinP, qD5VP_eq]
    simp only [List.map_cons, List.map_nil, pmD5VP_eq]
    rw [show g0C = ((g0 : ℝ) : ℂ) from rfl, evalK16_ofReal, evalK16_ofReal, evalK16_ofReal]
    have hlin : evalQR g0 [-certMid, (1:ℚ)] = g0 - ((certMid:ℚ):ℝ) := by
      show ((-certMid : ℚ):ℝ) + g0 * (((1:ℚ):ℝ) + g0 * 0) = _
      push_cast; ring
    have hpm : evalQR g0 [pmD5V] = ((pmD5V:ℚ):ℝ) := by
      show ((pmD5V:ℚ):ℝ) + g0 * 0 = _
      ring
    rw [hlin, hpm]
    push_cast; ring
  rw [hL, hR] at hZ
  have hval : evalR D5V = (g0 - ((certMid:ℚ):ℝ)) * evalQR g0 qD5V + ((pmD5V:ℚ):ℝ) := by
    have hre := congrArg Complex.re hZ
    simpa [evalR] using hre
  have hpos : 0 < evalR D5V := cert_pos_of_eval hval cert_margin_D5V
  linarith

lemma xE2_sq_add : xE2 ^ 2 + yE2 ^ 2 = 1 := by
  have h := isOneKZ_sound g0C _ e2_unit_Z
  rw [evalK16Z_kaddZ _ _ _ (kmulZ_valid _ _ C2HZ_valid C2HZ_valid)
        (kmulZ_valid _ _ S2HZ_valid S2HZ_valid),
      evalK16Z_kmulZ _ _ C2HZ_valid C2HZ_valid,
      evalK16Z_kmulZ _ _ S2HZ_valid S2HZ_valid,
      C2HZ_eval, S2HZ_eval, ← evalR_ofReal C2H, ← evalR_ofReal S2H] at h
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Complex.one_re] at hre
  unfold xE2 yE2
  linear_combination hre

lemma yE2_pos : 0 < yE2 := cert_pos cert_id_S2H cert_margin_S2H

lemma u1Val_sq : u1Val ^ 2 = evalK16 g0C C2H + iVal * evalK16 g0C S2H := by
  have hxy := xE2_sq_add
  have hy := yE2_pos
  have hx2 : xE2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg yE2]
  have hxu : xE2 ≤ 1 := by nlinarith
  have hxl : -1 ≤ xE2 := by nlinarith
  have ha : (0:ℝ) ≤ (1 + xE2) / 2 := by linarith
  have hb : (0:ℝ) ≤ (1 - xE2) / 2 := by linarith
  have ha2 : Real.sqrt ((1 + xE2)/2) ^ 2 = (1 + xE2)/2 := Real.sq_sqrt ha
  have hb2 : Real.sqrt ((1 - xE2)/2) ^ 2 = (1 - xE2)/2 := Real.sq_sqrt hb
  have hab : Real.sqrt ((1 + xE2)/2) * Real.sqrt ((1 - xE2)/2) = yE2 / 2 := by
    rw [← Real.sqrt_mul ha]
    have h4 : (1 + xE2)/2 * ((1 - xE2)/2) = (yE2/2)^2 := by nlinarith
    rw [h4, Real.sqrt_sq (by linarith : (0:ℝ) ≤ yE2/2)]
  have hC : ((xE2 : ℝ) : ℂ) = evalK16 g0C C2H := evalR_ofReal C2H
  have hS : ((yE2 : ℝ) : ℂ) = evalK16 g0C S2H := evalR_ofReal S2H
  unfold u1Val iVal
  rw [← hC, ← hS]
  set A := Real.sqrt ((1 + xE2)/2) with hA
  set B := Real.sqrt ((1 - xE2)/2) with hB
  have expand : (((A : ℝ) : ℂ) + Complex.I * ((B : ℝ) : ℂ)) ^ 2
      = (((A^2 - B^2 : ℝ)) : ℂ) + ((2*(A*B) : ℝ) : ℂ) * Complex.I := by
    push_cast
    linear_combination ((B : ℂ))^2 * Complex.I_sq
  rw [expand, ha2, hb2, hab]
  push_cast
  ring

lemma sVal_sq (k : ℕ) (hk : k < 4) : sVal k ^ 2 = evalK16 g0C (covK k) := by
  rw [sVal, ← Complex.ofReal_pow, Real.sq_sqrt (cover_modulus_nonneg k hk), evalR_ofReal]

@[simp] lemma iVal_sq : iVal ^ 2 = -1 := by rw [iVal]; exact Complex.I_sq

lemma c5Val_sq :
    c5Val ^ 2 = -(evalK16 g0C OA5) * c5Val - evalK16 g0C OB5 := by
  have hoa : ((oaR : ℝ) : ℂ) = evalK16 g0C OA5 := by rw [oaR]; exact evalR_ofReal OA5
  have hob : ((obR : ℝ) : ℂ) = evalK16 g0C OB5 := by rw [obR]; exact evalR_ofReal OB5
  set s := Real.sqrt (oaR ^ 2 - 4 * obR) with hsdef
  have hs : s ^ 2 = oaR ^ 2 - 4 * obR := Real.sq_sqrt c5_discr_nonneg
  have hreal : ((-oaR + s) / 2) ^ 2 = -oaR * ((-oaR + s) / 2) - obR := by
    linear_combination (1/4 : ℝ) * hs
  have hc5 : c5Val = (((-oaR + s) / 2 : ℝ) : ℂ) := by rw [c5Val]
  rw [hc5, ← hoa, ← hob, ← Complex.ofReal_pow, hreal]
  push_cast; ring

/-! ## 5. The ring hom phi : RElt -> C -/

noncomputable def evalKey (key : ℕ) (v : K16) : ℂ :=
  let cov := key % 16
  let ei := key / 16 % 2
  let e5 := key / 32 % 2
  let e1 := key / 64
  let base := evalK16 g0C v
  let scov := ((if cov % 2 = 1 then sVal 0 else 1) *
               (if (cov / 2) % 2 = 1 then sVal 1 else 1) *
               (if (cov / 4) % 2 = 1 then sVal 2 else 1) *
               (if (cov / 8) % 2 = 1 then sVal 3 else 1))
  base * scov * (iVal ^ ei) * (c5Val ^ e5) * (u1Val ^ e1)

noncomputable def phi (A : RElt) : ℂ :=
  (A.map fun p => evalKey p.1 p.2).sum

@[simp] theorem phi_nil : phi [] = 0 := rfl

theorem phi_rK (v : K16) : phi (rK v) = evalK16 g0C v := by
  simp [phi, rK, evalKey]

lemma evalKey_kadd_key (k : ℕ) (v w : K16) :
    evalKey k (kadd v w) = evalKey k v + evalKey k w := by
  unfold evalKey
  rw [evalK16_kadd]
  ring

@[simp] lemma phi_cons (p : ℕ × K16) (rest : RElt) :
    phi (p :: rest) = evalKey p.1 p.2 + phi rest := by
  simp [phi]

lemma evalK16_of_isZeroK (g : ℂ) :
    ∀ (v : List ℚ), isZeroK v = true → evalK16 g v = 0 := by
  intro v
  induction' v with a v' ih
  · intro _; simp [evalK16]
  · intro h
    simp only [isZeroK, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨ha, hv'⟩ := h
    rw [evalK16_cons, ha, ih (by simpa [isZeroK] using hv')]; simp

lemma evalKey_of_isZeroK (k : ℕ) (v : K16) (h : isZeroK v = true) :
    evalKey k v = 0 := by
  simp only [evalKey, evalK16_of_isZeroK g0C v h, zero_mul]

lemma phi_insertAdd (acc : RElt) (k : ℕ) (v : K16) :
    phi (insertAdd acc k v) = phi acc + evalKey k v := by
  induction' acc with p rest ih
  · simp only [insertAdd]
    split
    · rename_i hz; rw [evalKey_of_isZeroK k v hz]; simp
    · simp
  · obtain ⟨k', v'⟩ := p
    simp only [insertAdd]
    split
    · split
      · rename_i hz; rw [evalKey_of_isZeroK k v hz]; simp
      · simp only [phi_cons]; ring
    · split
      · rename_i hkk
        have hk : k = k' := by simpa using hkk
        split
        · rename_i hw
          have hz : evalKey k' v' + evalKey k' v = 0 := by
            rw [← evalKey_kadd_key]; exact evalKey_of_isZeroK k' (kadd v' v) hw
          simp only [phi_cons]; rw [hk]; linear_combination -hz
        · rename_i hw
          simp only [phi_cons]; rw [hk]
          rw [evalKey_kadd_key]; ring
      · simp only [phi_cons]; rw [ih]; ring

lemma phi_foldl_insertAdd (L : List (ℕ × K16)) (acc : RElt) :
    phi (L.foldl (fun a p => insertAdd a p.1 p.2) acc)
      = phi acc + (L.map (fun p => evalKey p.1 p.2)).sum := by
  induction' L with p L' ih generalizing acc
  · simp
  · simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih (insertAdd acc p.1 p.2), phi_insertAdd]
    ring

theorem phi_radd (A B : RElt) : phi (radd A B) = phi A + phi B := by
  unfold radd
  rw [phi_foldl_insertAdd]
  rfl

lemma phi_rneg (A : RElt) : phi (rneg A) = -phi A := by
  unfold rneg
  induction A with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, phi_cons, ih]
    have hneg : evalKey p.1 (kscale (-1) p.2) = -evalKey p.1 p.2 := by
      simp only [evalKey, evalK16_kscale]
      push_cast; ring
    rw [hneg]; ring

noncomputable def scov (cov : ℕ) : ℂ :=
  (if cov % 2 = 1 then sVal 0 else 1) * (if (cov / 2) % 2 = 1 then sVal 1 else 1) *
  (if (cov / 4) % 2 = 1 then sVal 2 else 1) * (if (cov / 8) % 2 = 1 then sVal 3 else 1)

private lemma scov_0  : scov 0  = 1 := by simp [scov]
private lemma scov_1  : scov 1  = sVal 0 := by simp [scov]
private lemma scov_2  : scov 2  = sVal 1 := by simp [scov]
private lemma scov_4  : scov 4  = sVal 2 := by simp [scov]
private lemma scov_6  : scov 6  = sVal 1 * sVal 2 := by simp [scov]
private lemma scov_8  : scov 8  = sVal 3 := by simp [scov]
private lemma scov_12 : scov 12 = sVal 2 * sVal 3 := by simp [scov]

noncomputable def monVal (cov ei e5 e1 : ℕ) (c : K16) : ℂ :=
  evalK16 g0C c * scov cov * iVal ^ ei * c5Val ^ e5 * u1Val ^ e1

lemma evalKey_eq_monVal (key : ℕ) (v : K16) :
    evalKey key v = monVal (key % 16) (key / 16 % 2) (key / 32 % 2) (key / 64) v := by
  simp only [evalKey, monVal, scov]

lemma encKey_decode (cov ei e5 e1 : ℕ) (hcov : cov < 16) (hei : ei < 2)
    (he5 : e5 < 2) (he1 : e1 < 2) :
    encKey cov ei e5 e1 % 16 = cov ∧ encKey cov ei e5 e1 / 16 % 2 = ei ∧
    encKey cov ei e5 e1 / 32 % 2 = e5 ∧ encKey cov ei e5 e1 / 64 = e1 := by
  unfold encKey; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

lemma evalKey_encKey (cov ei e5 e1 : ℕ) (c : K16) (hcov : cov < 16) (hei : ei < 2)
    (he5 : e5 < 2) (he1 : e1 < 2) :
    evalKey (encKey cov ei e5 e1) c = monVal cov ei e5 e1 c := by
  rw [evalKey_eq_monVal]
  obtain ⟨h1, h2, h3, h4⟩ := encKey_decode cov ei e5 e1 hcov hei he5 he1
  rw [h1, h2, h3, h4]

lemma red3_sum (cov ei e5 e1 : ℕ) (c : K16) (hcov : cov < 16) (hei : ei < 2)
    (he1 : e1 < 2) (he5 : e5 < 3) :
    ((red3 (cov, ei, e5, e1, c)).map (fun p => evalKey p.1 p.2)).sum
      = monVal cov ei e5 e1 c := by
  simp only [red3]
  split_ifs with h
  · have he : e5 = 2 := by omega
    subst he
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [evalKey_encKey cov ei 1 e1 _ hcov hei (by norm_num) he1,
        evalKey_encKey cov ei 0 e1 _ hcov hei (by norm_num) he1]
    simp only [monVal, evalK16_kscale, evalK16_kmul]
    push_cast
    linear_combination
      (-(evalK16 g0C c * scov cov * iVal ^ ei * u1Val ^ e1)) * c5Val_sq
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [evalKey_encKey cov ei e5 e1 _ hcov hei (by omega) he1]

lemma red2_red3_sum (cov ei e5 e1 : ℕ) (c : K16) (hcov : cov < 16) (hei : ei < 4)
    (he5 : e5 < 3) (he1 : e1 < 2) :
    ((red3 (red2 (cov, ei, e5, e1, c))).map (fun p => evalKey p.1 p.2)).sum
      = monVal cov ei e5 e1 c := by
  simp only [red2]
  split_ifs with h
  · rw [red3_sum cov (ei - 2) e5 e1 (kscale (-1) c) hcov (by omega) he1 he5]
    simp only [monVal, evalK16_kscale]
    have hpow : iVal ^ ei = iVal ^ (ei - 2) * iVal ^ 2 := by
      rw [← pow_add]; congr 1; omega
    rw [hpow, iVal_sq]
    push_cast; ring
  · rw [red3_sum cov ei e5 e1 c hcov (by omega) he1 he5]

lemma contrib_sound (cov ei e5 e1 : ℕ) (c : K16) (hcov : cov < 16) (hei : ei < 3)
    (he5 : e5 < 3) (he1 : e1 < 3) :
    ((contrib cov ei e5 e1 c).map (fun p => evalKey p.1 p.2)).sum = monVal cov ei e5 e1 c := by
  simp only [contrib, red1]
  split_ifs with h
  · have he : e1 = 2 := by omega
    subst he
    simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.map_append, List.sum_append]
    rw [red2_red3_sum cov ei e5 0 (kmul c C2H) hcov (by omega) he5 (by norm_num),
        red2_red3_sum cov (ei + 1) e5 0 (kmul c S2H) hcov (by omega) he5 (by norm_num)]
    simp only [monVal, evalK16_kmul, pow_succ, pow_zero, mul_one]
    linear_combination
      (-(evalK16 g0C c * scov cov * c5Val ^ e5 * iVal ^ ei)) * u1Val_sq
  · simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    rw [red2_red3_sum cov ei e5 e1 c hcov (by omega) he5 (by omega)]

lemma evalK16_covCorr (m : ℕ) (c : K16) :
    evalK16 g0C (covCorr m c) = evalK16 g0C c *
      ((if (m >>> 0) &&& 1 == 1 then evalK16 g0C (covK 0) else 1) *
       (if (m >>> 1) &&& 1 == 1 then evalK16 g0C (covK 1) else 1) *
       (if (m >>> 2) &&& 1 == 1 then evalK16 g0C (covK 2) else 1) *
       (if (m >>> 3) &&& 1 == 1 then evalK16 g0C (covK 3) else 1)) := by
  unfold covCorr
  have hr : List.range 4 = [0, 1, 2, 3] := rfl
  rw [hr]
  simp only [List.foldl_cons, List.foldl_nil]
  split_ifs <;> (try simp only [evalK16_kmul]) <;> ring

set_option maxHeartbeats 2000000 in
lemma cover_identity (A B : ℕ) (hA : A < 16) (hB : B < 16) :
    scov (A ^^^ B) *
      ((if ((A &&& B) >>> 0) &&& 1 == 1 then evalK16 g0C (covK 0) else 1) *
       (if ((A &&& B) >>> 1) &&& 1 == 1 then evalK16 g0C (covK 1) else 1) *
       (if ((A &&& B) >>> 2) &&& 1 == 1 then evalK16 g0C (covK 2) else 1) *
       (if ((A &&& B) >>> 3) &&& 1 == 1 then evalK16 g0C (covK 3) else 1))
    = scov A * scov B := by
  have s0 := sVal_sq 0 (by norm_num)
  have s1 := sVal_sq 1 (by norm_num)
  have s2 := sVal_sq 2 (by norm_num)
  have s3 := sVal_sq 3 (by norm_num)
  rw [← s0, ← s1, ← s2, ← s3]
  interval_cases A <;> interval_cases B <;> simp only [scov, Nat.reduceXor, Nat.reduceAnd,
    Nat.reduceShiftRight, Nat.reduceMod, Nat.reduceDiv, Nat.reduceBEq, Nat.reduceEqDiff,
    Bool.false_eq_true, ite_false, ite_true, one_mul, mul_one] <;> ring

lemma monVal_product (ka kb : ℕ) (va vb : K16) :
    monVal ((ka % 16) ^^^ (kb % 16)) (ka / 16 % 2 + kb / 16 % 2)
      (ka / 32 % 2 + kb / 32 % 2) (ka / 64 + kb / 64)
      (covCorr ((ka % 16) &&& (kb % 16)) (kmul va vb))
    = evalKey ka va * evalKey kb vb := by
  rw [evalKey_eq_monVal ka va, evalKey_eq_monVal kb vb]
  simp only [monVal, evalK16_covCorr, evalK16_kmul, pow_add]
  have key := cover_identity (ka % 16) (kb % 16)
    (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
  linear_combination (evalK16 g0C va * evalK16 g0C vb *
      iVal ^ (ka / 16 % 2) * iVal ^ (kb / 16 % 2) *
      c5Val ^ (ka / 32 % 2) * c5Val ^ (kb / 32 % 2) *
      u1Val ^ (ka / 64) * u1Val ^ (kb / 64)) * key

lemma phi_foldl_inner (ka : ℕ) (va : K16) (hka : ka < 128) :
    ∀ (C : RElt), (∀ p ∈ C, p.1 < 128) → ∀ acc : RElt,
    phi (C.foldl (fun acc pb =>
      (contrib ((ka % 16) ^^^ (pb.1 % 16)) (ka / 16 % 2 + pb.1 / 16 % 2)
        (ka / 32 % 2 + pb.1 / 32 % 2) (ka / 64 + pb.1 / 64)
        (covCorr ((ka % 16) &&& (pb.1 % 16)) (kmul va pb.2))).foldl
        (fun a p => insertAdd a p.1 p.2) acc) acc)
    = phi acc + evalKey ka va * phi C := by
  intro C
  induction' C with pb C' ih
  · intro _ acc; simp
  · intro hC acc
    have hpb : pb.1 < 128 := hC pb (by simp)
    have hcov : (ka % 16) ^^^ (pb.1 % 16) < 16 := by
      have h := Nat.xor_lt_two_pow (x := ka % 16) (y := pb.1 % 16) (n := 4)
        (by simp only [Nat.reducePow]; omega) (by simp only [Nat.reducePow]; omega)
      simpa using h
    simp only [List.foldl_cons, phi_cons]
    rw [ih (fun p hp => hC p (List.mem_cons_of_mem _ hp))]
    rw [phi_foldl_insertAdd,
      contrib_sound ((ka % 16) ^^^ (pb.1 % 16)) (ka / 16 % 2 + pb.1 / 16 % 2)
        (ka / 32 % 2 + pb.1 / 32 % 2) (ka / 64 + pb.1 / 64)
        (covCorr ((ka % 16) &&& (pb.1 % 16)) (kmul va pb.2))
        hcov (by omega) (by omega) (by omega),
      monVal_product]
    ring

lemma phi_foldl_outer (B : RElt) (hB : ∀ p ∈ B, p.1 < 128) :
    ∀ (A : RElt), (∀ p ∈ A, p.1 < 128) → ∀ acc : RElt,
    phi (A.foldl (fun acc pa => B.foldl (fun acc pb =>
      (contrib ((pa.1 % 16) ^^^ (pb.1 % 16)) (pa.1 / 16 % 2 + pb.1 / 16 % 2)
        (pa.1 / 32 % 2 + pb.1 / 32 % 2) (pa.1 / 64 + pb.1 / 64)
        (covCorr ((pa.1 % 16) &&& (pb.1 % 16)) (kmul pa.2 pb.2))).foldl
        (fun a p => insertAdd a p.1 p.2) acc) acc) acc)
    = phi acc + phi A * phi B := by
  intro A
  induction' A with pa A' ih
  · intro _ acc; simp
  · intro hA acc
    have hpa : pa.1 < 128 := hA pa (by simp)
    simp only [List.foldl_cons, phi_cons]
    rw [ih (fun p hp => hA p (List.mem_cons_of_mem _ hp))]
    rw [phi_foldl_inner pa.1 pa.2 hpa B hB acc]
    ring

theorem phi_rmul (A B : RElt) (hA : ∀ p ∈ A, p.1 < 128) (hB : ∀ p ∈ B, p.1 < 128) :
    phi (rmul A B) = phi A * phi B := by
  have h := phi_foldl_outer B hB A hA []
  simp only [phi_nil, zero_add] at h
  exact h

/-! ## 5b. `REltZ` layer and `u1_unitZ` -/

private abbrev REltZ := List (ℕ × K16Z)

private def REltZ.Valid (A : REltZ) : Prop := ∀ p ∈ A, p.1 < 128 ∧ p.2.Valid

private noncomputable def evalKeyZ (key : ℕ) (v : K16Z) : ℂ :=
  let cov := key % 16
  let ei := key / 16 % 2
  let e5 := key / 32 % 2
  let e1 := key / 64
  let base := evalK16Z g0C v
  base * scov cov * (iVal ^ ei) * (c5Val ^ e5) * (u1Val ^ e1)

private noncomputable def phiZ (A : REltZ) : ℂ :=
  (A.map fun p => evalKeyZ p.1 p.2).sum

@[simp] private lemma phiZ_nil : phiZ [] = 0 := rfl
@[simp] private lemma phiZ_cons (p : ℕ × K16Z) (rest : REltZ) :
    phiZ (p :: rest) = evalKeyZ p.1 p.2 + phiZ rest := rfl

private lemma evalKeyZ_of_isZeroKZ (k : ℕ) (v : K16Z) (h : isZeroKZ v = true) :
    evalKeyZ k v = 0 := by
  simp only [evalKeyZ, isZeroKZ_sound g0C v h, zero_mul]

private lemma evalKeyZ_kaddZ (k : ℕ) (v w : K16Z) (hv : v.Valid) (hw : w.Valid) :
    evalKeyZ k (kaddZ v w) = evalKeyZ k v + evalKeyZ k w := by
  unfold evalKeyZ
  rw [evalK16Z_kaddZ g0C v w hv hw]
  ring

private def insertAddZ : REltZ → ℕ → K16Z → REltZ
  | [], k, v => if isZeroKZ v then [] else [(k, v)]
  | (k', v') :: rest, k, v =>
    if k < k' then
      if isZeroKZ v then (k', v') :: rest else (k, v) :: (k', v') :: rest
    else if k == k' then
      let w := kaddZ v' v
      if isZeroKZ w then rest else (k, w) :: rest
    else (k', v') :: insertAddZ rest k v

private lemma insertAddZ_valid (acc : REltZ) (k : ℕ) (v : K16Z)
    (hacc : REltZ.Valid acc) (hk : k < 128) (hv : v.Valid) :
    REltZ.Valid (insertAddZ acc k v) := by
  induction acc with
  | nil =>
    intro p hp
    simp only [insertAddZ] at hp
    split_ifs at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp; rw [hp]; exact ⟨hk, hv⟩
  | cons q rest ih =>
    rcases q with ⟨k', v'⟩
    have hmem_head : (k', v') ∈ (k', v') :: rest := by simp
    have hrest : REltZ.Valid rest := fun r hr => hacc r (List.mem_cons_of_mem _ hr)
    intro p hp
    simp only [insertAddZ] at hp
    split_ifs at hp
    · exact hacc p (by simpa using hp)
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | rfl | hp
      · exact ⟨hk, hv⟩
      · exact hacc (k', v') hmem_head
      · exact hrest p hp
    · exact hrest p hp
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨hk, kaddZ_valid v' v (hacc (k', v') hmem_head).2 hv⟩
      · exact hrest p hp
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hacc (k', v') hmem_head
      · exact ih hrest p hp

private lemma phiZ_insertAddZ (acc : REltZ) (k : ℕ) (v : K16Z)
    (hacc : REltZ.Valid acc) (hv : v.Valid) :
    phiZ (insertAddZ acc k v) = phiZ acc + evalKeyZ k v := by
  induction acc with
  | nil =>
    simp only [insertAddZ]
    split_ifs with hz
    · rw [evalKeyZ_of_isZeroKZ k v hz]; simp
    · simp
  | cons q rest ih =>
    rcases q with ⟨k', v'⟩
    have hmem_head : (k', v') ∈ (k', v') :: rest := by simp
    have hv' : v'.Valid := (hacc (k', v') hmem_head).2
    simp only [insertAddZ]
    split_ifs with hlt hz hkk hw
    · rw [evalKeyZ_of_isZeroKZ k v hz]; simp
    · simp only [phiZ_cons]; ring
    · have hk : k = k' := beq_iff_eq.mp hkk
      have hz2 : evalKeyZ k' v' + evalKeyZ k' v = 0 := by
        rw [← evalKeyZ_kaddZ k' v' v hv' hv]
        exact evalKeyZ_of_isZeroKZ k' (kaddZ v' v) hw
      simp only [phiZ_cons]; rw [hk]; linear_combination -hz2
    · have hk : k = k' := beq_iff_eq.mp hkk
      simp only [phiZ_cons]; rw [hk]
      rw [evalKeyZ_kaddZ k' v' v hv' hv]; ring
    · simp only [phiZ_cons]
      rw [ih (fun r hr => hacc r (List.mem_cons_of_mem _ hr))]
      ring

private def raddZ (A B : REltZ) : REltZ :=
  B.foldl (fun acc p => insertAddZ acc p.1 p.2) A

private def rnegZ (A : REltZ) : REltZ :=
  A.map (fun p => (p.1, kscaleZ (-1) p.2))

private def rKZ (v : K16Z) : REltZ := [(0, v)]
private def roneZ : REltZ := rKZ oneK16Z

private lemma foldl_insertAddZ_valid (L : REltZ) (acc : REltZ)
    (hL : REltZ.Valid L) (hacc : REltZ.Valid acc) :
    REltZ.Valid (L.foldl (fun a p => insertAddZ a p.1 p.2) acc) := by
  induction L generalizing acc with
  | nil => simpa using hacc
  | cons q L' ih =>
    simp only [List.foldl_cons]
    have hq := hL q (by simp)
    exact ih (insertAddZ acc q.1 q.2) (fun r hr => hL r (List.mem_cons_of_mem _ hr))
      (insertAddZ_valid acc q.1 q.2 hacc hq.1 hq.2)

private lemma phiZ_foldl_insertAddZ (L : REltZ) (acc : REltZ)
    (hL : REltZ.Valid L) (hacc : REltZ.Valid acc) :
    phiZ (L.foldl (fun a p => insertAddZ a p.1 p.2) acc)
      = phiZ acc + (L.map (fun p => evalKeyZ p.1 p.2)).sum := by
  induction L generalizing acc with
  | nil => simp
  | cons q L' ih =>
    have hq := hL q (by simp)
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih (insertAddZ acc q.1 q.2) (fun r hr => hL r (List.mem_cons_of_mem _ hr))
        (insertAddZ_valid acc q.1 q.2 hacc hq.1 hq.2),
      phiZ_insertAddZ acc q.1 q.2 hacc hq.2]
    ring

private lemma raddZ_valid (A B : REltZ) (hA : REltZ.Valid A) (hB : REltZ.Valid B) :
    REltZ.Valid (raddZ A B) :=
  foldl_insertAddZ_valid B A hB hA

private lemma phiZ_raddZ (A B : REltZ) (hA : REltZ.Valid A) (hB : REltZ.Valid B) :
    phiZ (raddZ A B) = phiZ A + phiZ B :=
  phiZ_foldl_insertAddZ B A hB hA

private lemma rnegZ_valid (A : REltZ) (hA : REltZ.Valid A) : REltZ.Valid (rnegZ A) := by
  intro p hp
  simp only [rnegZ, List.mem_map] at hp
  rcases hp with ⟨q, hq, rfl⟩
  have h := hA q hq
  exact ⟨h.1, kscaleZ_valid (-1) q.2 h.2⟩

private lemma phiZ_rnegZ (A : REltZ) : phiZ (rnegZ A) = -phiZ A := by
  unfold rnegZ
  induction A with
  | nil => simp
  | cons q rest ih =>
    simp only [List.map_cons, phiZ_cons, ih]
    have hneg : evalKeyZ q.1 (kscaleZ (-1) q.2) = -evalKeyZ q.1 q.2 := by
      simp only [evalKeyZ, evalK16Z_kscaleZ]
      push_cast; ring
    rw [hneg]; ring

private def reduceREltZ (A : REltZ) : REltZ :=
  A.map (fun p => (p.1, reduceDen p.2))

set_option maxHeartbeats 2000000 in
private lemma reduceREltZ_valid (A : REltZ) (hA : REltZ.Valid A) : REltZ.Valid (reduceREltZ A) := by
  intro p hp
  rw [reduceREltZ, List.mem_map] at hp
  rcases hp with ⟨q, hq, hpq⟩
  have h := hA q hq
  have hp1 : p.1 = q.1 := (congrArg Prod.fst hpq).symm
  have hp2 : p.2 = reduceDen q.2 := (congrArg Prod.snd hpq).symm
  rw [hp1, hp2]
  exact ⟨h.1, reduceDen_valid q.2 h.2⟩

set_option maxHeartbeats 2000000 in
private lemma phiZ_reduceREltZ (A : REltZ) (hA : REltZ.Valid A) : phiZ (reduceREltZ A) = phiZ A := by
  induction A with
  | nil => rfl
  | cons q rest ih =>
    have hq := hA q (by simp)
    have hL : reduceREltZ (q :: rest) = (q.1, reduceDen q.2) :: reduceREltZ rest := by
      simp only [reduceREltZ, List.map_cons]
    rw [hL, phiZ_cons, phiZ_cons, ih (fun r hr => hA r (List.mem_cons_of_mem _ hr))]
    dsimp only
    have hev : evalKeyZ q.1 (reduceDen q.2) = evalKeyZ q.1 q.2 := by
      unfold evalKeyZ; rw [evalK16Z_reduceDen g0C q.2 hq.2]
    rw [hev]

private def red1Z (cov ei e5 e1 : ℕ) (c : K16Z) : List (ℕ × ℕ × ℕ × ℕ × K16Z) :=
  if e1 ≥ 2 then
    [(cov, ei, e5, e1 - 2, kmulZ c C2HZ), (cov, ei + 1, e5, e1 - 2, kmulZ c S2HZ)]
  else [(cov, ei, e5, e1, c)]

private def red2Z : ℕ × ℕ × ℕ × ℕ × K16Z → ℕ × ℕ × ℕ × ℕ × K16Z
  | (cov, ei, e5, e1, c) =>
    if ei ≥ 2 then (cov, ei - 2, e5, e1, kscaleZ (-1) c) else (cov, ei, e5, e1, c)

private def red3Z : ℕ × ℕ × ℕ × ℕ × K16Z → REltZ
  | (cov, ei, e5, e1, c) =>
    if e5 ≥ 2 then
      [(encKey cov ei (e5 - 1) e1, kscaleZ (-1) (kmulZ c OA5Z)),
       (encKey cov ei (e5 - 2) e1, kscaleZ (-1) (kmulZ c OB5Z))]
    else [(encKey cov ei e5 e1, c)]

private def contribZ (cov ei e5 e1 : ℕ) (c : K16Z) : REltZ :=
  ((red1Z cov ei e5 e1 c).map red2Z).flatMap red3Z

private def covKZ : ℕ → K16Z
  | 0 => M0Z
  | 1 => M1Z
  | 2 => M3Z
  | _ => M9Z

private lemma covKZ_eval (b : ℕ) : evalK16Z g0C (covKZ b) = evalK16 g0C (covK b) := by
  rcases b with _ | _ | _ | _
  · exact M0Z_eval
  · exact M1Z_eval
  · exact M3Z_eval
  · exact M9Z_eval

private lemma covKZ_valid (b : ℕ) : (covKZ b).Valid := by
  rcases b with _ | _ | _ | _
  · exact M0Z_valid
  · exact M1Z_valid
  · exact M3Z_valid
  · exact M9Z_valid

private def covCorrZ (m : ℕ) (c : K16Z) : K16Z :=
  if m == 0 then c
  else (List.range 4).foldl (fun acc b => if (m >>> b) &&& 1 == 1 then kmulZ acc (covKZ b) else acc) c

private def rmulZ (A B : REltZ) : REltZ :=
  A.foldl (init := ([] : REltZ)) fun acc pa =>
    B.foldl (init := acc) fun acc pb =>
      let ka := pa.1; let kb := pb.1
      let coef := covCorrZ ((ka % 16) &&& (kb % 16)) (kmulZ pa.2 pb.2)
      (contribZ ((ka % 16) ^^^ (kb % 16)) (ka / 16 % 2 + kb / 16 % 2)
        (ka / 32 % 2 + kb / 32 % 2) (ka / 64 + kb / 64) coef).foldl
        (fun a p => insertAddZ a p.1 p.2) acc

private def rU1iZ : REltZ := [(64, C2HZ), (80, kscaleZ (-1) S2HZ)]

private def rconjZ (A : REltZ) : REltZ :=
  A.foldl (init := ([] : REltZ)) fun acc p =>
    let v := if p.1 / 16 % 2 == 1 then kscaleZ (-1) p.2 else p.2
    let base : REltZ := [(p.1 % 64, v)]
    raddZ acc (if p.1 / 64 == 1 then rmulZ base rU1iZ else base)

private noncomputable def monValZ (cov ei e5 e1 : ℕ) (c : K16Z) : ℂ :=
  evalK16Z g0C c * scov cov * iVal ^ ei * c5Val ^ e5 * u1Val ^ e1

private lemma evalKeyZ_eq_monValZ (key : ℕ) (v : K16Z) :
    evalKeyZ key v = monValZ (key % 16) (key / 16 % 2) (key / 32 % 2) (key / 64) v := by
  simp only [evalKeyZ, monValZ]

private lemma evalKeyZ_encKey (cov ei e5 e1 : ℕ) (c : K16Z) (hcov : cov < 16) (hei : ei < 2)
    (he5 : e5 < 2) (he1 : e1 < 2) :
    evalKeyZ (encKey cov ei e5 e1) c = monValZ cov ei e5 e1 c := by
  rw [evalKeyZ_eq_monValZ]
  obtain ⟨h1, h2, h3, h4⟩ := encKey_decode cov ei e5 e1 hcov hei he5 he1
  rw [h1, h2, h3, h4]

private lemma red2Z_bounds (cov ei e5 e1 : ℕ) (c : K16Z)
    (hcov : cov < 16) (hei : ei < 4) (he5 : e5 < 3) (he1 : e1 < 2) (hc : c.Valid) :
    let t := red2Z (cov, ei, e5, e1, c)
    t.1 < 16 ∧ t.2.1 < 2 ∧ t.2.2.1 < 3 ∧ t.2.2.2.1 < 2 ∧ t.2.2.2.2.Valid := by
  dsimp only [red2Z]
  split_ifs <;> dsimp only
  · exact ⟨hcov, by omega, he5, he1, kscaleZ_valid _ _ hc⟩
  · exact ⟨hcov, by omega, he5, he1, hc⟩

private lemma red3Z_valid (t : ℕ × ℕ × ℕ × ℕ × K16Z)
    (hcov : t.1 < 16) (hei : t.2.1 < 2) (he5 : t.2.2.1 < 3) (he1 : t.2.2.2.1 < 2)
    (hc : t.2.2.2.2.Valid) :
    REltZ.Valid (red3Z t) := by
  rcases t with ⟨cov, ei, e5, e1, c⟩
  dsimp at hcov hei he5 he1 hc
  intro p hp
  simp only [red3Z] at hp
  split_ifs at hp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨by simp only [encKey]; omega, kscaleZ_valid _ _ (kmulZ_valid _ _ hc OA5Z_valid)⟩
    · exact ⟨by simp only [encKey]; omega, kscaleZ_valid _ _ (kmulZ_valid _ _ hc OB5Z_valid)⟩
  · simp only [List.mem_singleton] at hp; rw [hp]
    exact ⟨by simp only [encKey]; omega, hc⟩

private lemma red3Z_sum (cov ei e5 e1 : ℕ) (c : K16Z) (hcov : cov < 16) (hei : ei < 2)
    (he1 : e1 < 2) (he5 : e5 < 3) (hc : c.Valid) :
    ((red3Z (cov, ei, e5, e1, c)).map (fun p => evalKeyZ p.1 p.2)).sum
      = monValZ cov ei e5 e1 c := by
  simp only [red3Z]
  split_ifs with h
  · have he : e5 = 2 := by omega
    subst he
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [evalKeyZ_encKey cov ei 1 e1 _ hcov hei (by norm_num) he1,
        evalKeyZ_encKey cov ei 0 e1 _ hcov hei (by norm_num) he1]
    simp only [monValZ, evalK16Z_kscaleZ, evalK16Z_kmulZ _ _ hc OA5Z_valid,
      evalK16Z_kmulZ _ _ hc OB5Z_valid, OA5Z_eval, OB5Z_eval]
    push_cast
    linear_combination
      (-(evalK16Z g0C c * scov cov * iVal ^ ei * u1Val ^ e1)) * c5Val_sq
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [evalKeyZ_encKey cov ei e5 e1 _ hcov hei (by omega) he1]

private lemma red2Z_red3Z_sum (cov ei e5 e1 : ℕ) (c : K16Z) (hcov : cov < 16) (hei : ei < 4)
    (he5 : e5 < 3) (he1 : e1 < 2) (hc : c.Valid) :
    ((red3Z (red2Z (cov, ei, e5, e1, c))).map (fun p => evalKeyZ p.1 p.2)).sum
      = monValZ cov ei e5 e1 c := by
  simp only [red2Z]
  split_ifs with h
  · rw [red3Z_sum cov (ei - 2) e5 e1 (kscaleZ (-1) c) hcov (by omega) he1 he5 (kscaleZ_valid _ _ hc)]
    simp only [monValZ, evalK16Z_kscaleZ]
    have hpow : iVal ^ ei = iVal ^ (ei - 2) * iVal ^ 2 := by
      rw [← pow_add]; congr 1; omega
    rw [hpow, iVal_sq]
    push_cast; ring
  · rw [red3Z_sum cov ei e5 e1 c hcov (by omega) he1 he5 hc]

private lemma contribZ_valid (cov ei e5 e1 : ℕ) (c : K16Z)
    (hcov : cov < 16) (hei : ei < 3) (he5 : e5 < 3) (he1 : e1 < 3) (hc : c.Valid) :
    REltZ.Valid (contribZ cov ei e5 e1 c) := by
  intro p hp
  simp only [contribZ, red1Z] at hp
  split_ifs at hp
  · simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_append] at hp
    rcases hp with hp | hp
    · obtain ⟨b1, b2, b3, b4, b5⟩ := red2Z_bounds cov ei e5 (e1 - 2) (kmulZ c C2HZ)
        hcov (by omega) he5 (by omega) (kmulZ_valid _ _ hc C2HZ_valid)
      exact red3Z_valid _ b1 b2 b3 b4 b5 p hp
    · obtain ⟨b1, b2, b3, b4, b5⟩ := red2Z_bounds cov (ei + 1) e5 (e1 - 2) (kmulZ c S2HZ)
        hcov (by omega) he5 (by omega) (kmulZ_valid _ _ hc S2HZ_valid)
      exact red3Z_valid _ b1 b2 b3 b4 b5 p hp
  · simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil] at hp
    obtain ⟨b1, b2, b3, b4, b5⟩ := red2Z_bounds cov ei e5 e1 c
      hcov (by omega) he5 (by omega) hc
    exact red3Z_valid _ b1 b2 b3 b4 b5 p hp

private lemma contribZ_sound (cov ei e5 e1 : ℕ) (c : K16Z) (hcov : cov < 16) (hei : ei < 3)
    (he5 : e5 < 3) (he1 : e1 < 3) (hc : c.Valid) :
    ((contribZ cov ei e5 e1 c).map (fun p => evalKeyZ p.1 p.2)).sum = monValZ cov ei e5 e1 c := by
  simp only [contribZ, red1Z]
  split_ifs with h
  · have he : e1 = 2 := by omega
    subst he
    simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.map_append, List.sum_append]
    rw [red2Z_red3Z_sum cov ei e5 0 (kmulZ c C2HZ) hcov (by omega) he5 (by norm_num)
          (kmulZ_valid _ _ hc C2HZ_valid),
        red2Z_red3Z_sum cov (ei + 1) e5 0 (kmulZ c S2HZ) hcov (by omega) he5 (by norm_num)
          (kmulZ_valid _ _ hc S2HZ_valid)]
    simp only [monValZ, evalK16Z_kmulZ _ _ hc C2HZ_valid, evalK16Z_kmulZ _ _ hc S2HZ_valid,
      C2HZ_eval, S2HZ_eval, pow_succ, pow_zero, mul_one]
    linear_combination
      (-(evalK16Z g0C c * scov cov * c5Val ^ e5 * iVal ^ ei)) * u1Val_sq
  · simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    rw [red2Z_red3Z_sum cov ei e5 e1 c hcov (by omega) he5 (by omega) hc]

private lemma covCorrZ_step (m b : ℕ) (acc : K16Z) (hacc : acc.Valid) :
    (if (m >>> b) &&& 1 == 1 then kmulZ acc (covKZ b) else acc).Valid ∧
    evalK16Z g0C (if (m >>> b) &&& 1 == 1 then kmulZ acc (covKZ b) else acc) =
      evalK16Z g0C acc * (if (m >>> b) &&& 1 == 1 then evalK16 g0C (covK b) else 1) := by
  split_ifs
  · exact ⟨kmulZ_valid _ _ hacc (covKZ_valid b),
      by rw [evalK16Z_kmulZ _ _ hacc (covKZ_valid b), covKZ_eval]⟩
  · exact ⟨hacc, by ring⟩

private lemma covCorrZ_valid (m : ℕ) (c : K16Z) (hc : c.Valid) : (covCorrZ m c).Valid := by
  by_cases hm : m = 0
  · subst hm; simp [covCorrZ, hc]
  · unfold covCorrZ
    rw [if_neg (by simpa using hm)]
    have hr : List.range 4 = [0, 1, 2, 3] := rfl
    rw [hr]
    simp only [List.foldl_cons, List.foldl_nil]
    have s0 := covCorrZ_step m 0 c hc
    have s1 := covCorrZ_step m 1 _ s0.1
    have s2 := covCorrZ_step m 2 _ s1.1
    have s3 := covCorrZ_step m 3 _ s2.1
    exact s3.1

private lemma evalK16Z_covCorrZ (m : ℕ) (c : K16Z) (hc : c.Valid) :
    evalK16Z g0C (covCorrZ m c) = evalK16Z g0C c *
      ((if (m >>> 0) &&& 1 == 1 then evalK16 g0C (covK 0) else 1) *
       (if (m >>> 1) &&& 1 == 1 then evalK16 g0C (covK 1) else 1) *
       (if (m >>> 2) &&& 1 == 1 then evalK16 g0C (covK 2) else 1) *
       (if (m >>> 3) &&& 1 == 1 then evalK16 g0C (covK 3) else 1)) := by
  by_cases hm : m = 0
  · subst hm
    simp [covCorrZ]
  · unfold covCorrZ
    rw [if_neg (by simpa using hm)]
    have hr : List.range 4 = [0, 1, 2, 3] := rfl
    rw [hr]
    simp only [List.foldl_cons, List.foldl_nil]
    have s0 := covCorrZ_step m 0 c hc
    have s1 := covCorrZ_step m 1 _ s0.1
    have s2 := covCorrZ_step m 2 _ s1.1
    have s3 := covCorrZ_step m 3 _ s2.1
    rw [s3.2, s2.2, s1.2, s0.2]
    ring

private lemma monValZ_product (ka kb : ℕ) (va vb : K16Z) (hva : va.Valid) (hvb : vb.Valid) :
    monValZ ((ka % 16) ^^^ (kb % 16)) (ka / 16 % 2 + kb / 16 % 2)
      (ka / 32 % 2 + kb / 32 % 2) (ka / 64 + kb / 64)
      (covCorrZ ((ka % 16) &&& (kb % 16)) (kmulZ va vb))
    = evalKeyZ ka va * evalKeyZ kb vb := by
  rw [evalKeyZ_eq_monValZ ka va, evalKeyZ_eq_monValZ kb vb]
  simp only [monValZ, evalK16Z_covCorrZ _ _ (kmulZ_valid va vb hva hvb),
    evalK16Z_kmulZ va vb hva hvb, pow_add]
  have key := cover_identity (ka % 16) (kb % 16)
    (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
  linear_combination (evalK16Z g0C va * evalK16Z g0C vb *
      iVal ^ (ka / 16 % 2) * iVal ^ (kb / 16 % 2) *
      c5Val ^ (ka / 32 % 2) * c5Val ^ (kb / 32 % 2) *
      u1Val ^ (ka / 64) * u1Val ^ (kb / 64)) * key

private lemma rmulZ_foldl_inner_valid (ka : ℕ) (va : K16Z) (hka : ka < 128) (hva : va.Valid) :
    ∀ (C : REltZ), REltZ.Valid C → ∀ acc : REltZ, REltZ.Valid acc →
    REltZ.Valid (C.foldl (fun acc pb =>
      (contribZ ((ka % 16) ^^^ (pb.1 % 16)) (ka / 16 % 2 + pb.1 / 16 % 2)
        (ka / 32 % 2 + pb.1 / 32 % 2) (ka / 64 + pb.1 / 64)
        (covCorrZ ((ka % 16) &&& (pb.1 % 16)) (kmulZ va pb.2))).foldl
        (fun a p => insertAddZ a p.1 p.2) acc) acc) := by
  intro C hC acc hacc
  induction C generalizing acc with
  | nil => simpa using hacc
  | cons pb C' ih =>
    have hpb := hC pb (by simp)
    have hcov : (ka % 16) ^^^ (pb.1 % 16) < 16 := by
      have h := Nat.xor_lt_two_pow (x := ka % 16) (y := pb.1 % 16) (n := 4)
        (by simp only [Nat.reducePow]; omega) (by simp only [Nat.reducePow]; omega)
      simpa using h
    simp only [List.foldl_cons]
    refine ih (fun r hr => hC r (List.mem_cons_of_mem _ hr)) _ ?_
    refine foldl_insertAddZ_valid _ _ ?_ hacc
    exact contribZ_valid ((ka % 16) ^^^ (pb.1 % 16)) (ka / 16 % 2 + pb.1 / 16 % 2)
      (ka / 32 % 2 + pb.1 / 32 % 2) (ka / 64 + pb.1 / 64) _
      hcov (by omega) (by omega) (by omega) (covCorrZ_valid _ _ (kmulZ_valid _ _ hva hpb.2))

private lemma rmulZ_valid (A B : REltZ) (hA : REltZ.Valid A) (hB : REltZ.Valid B) :
    REltZ.Valid (rmulZ A B) := by
  unfold rmulZ
  suffices h : ∀ (L : REltZ), REltZ.Valid L → ∀ acc : REltZ, REltZ.Valid acc →
      REltZ.Valid (L.foldl (fun acc pa => B.foldl (fun acc pb =>
        (contribZ ((pa.1 % 16) ^^^ (pb.1 % 16)) (pa.1 / 16 % 2 + pb.1 / 16 % 2)
          (pa.1 / 32 % 2 + pb.1 / 32 % 2) (pa.1 / 64 + pb.1 / 64)
          (covCorrZ ((pa.1 % 16) &&& (pb.1 % 16)) (kmulZ pa.2 pb.2))).foldl
          (fun a p => insertAddZ a p.1 p.2) acc) acc) acc) from
    h A hA [] (fun _ h0 => by simp at h0)
  intro L hL acc hacc
  induction L generalizing acc with
  | nil => simpa using hacc
  | cons pa L' ih =>
    have hpa := hL pa (by simp)
    simp only [List.foldl_cons]
    exact ih (fun r hr => hL r (List.mem_cons_of_mem _ hr)) _
      (rmulZ_foldl_inner_valid pa.1 pa.2 hpa.1 hpa.2 B hB acc hacc)

private lemma phiZ_foldl_inner (ka : ℕ) (va : K16Z) (hka : ka < 128) (hva : va.Valid) :
    ∀ (C : REltZ), REltZ.Valid C → ∀ acc : REltZ, REltZ.Valid acc →
    phiZ (C.foldl (fun acc pb =>
      (contribZ ((ka % 16) ^^^ (pb.1 % 16)) (ka / 16 % 2 + pb.1 / 16 % 2)
        (ka / 32 % 2 + pb.1 / 32 % 2) (ka / 64 + pb.1 / 64)
        (covCorrZ ((ka % 16) &&& (pb.1 % 16)) (kmulZ va pb.2))).foldl
        (fun a p => insertAddZ a p.1 p.2) acc) acc)
    = phiZ acc + evalKeyZ ka va * phiZ C := by
  intro C
  induction C with
  | nil => intro _ acc _; simp
  | cons pb C' ih =>
    intro hC acc hacc
    have hpb := hC pb (by simp)
    have hcov : (ka % 16) ^^^ (pb.1 % 16) < 16 := by
      have h := Nat.xor_lt_two_pow (x := ka % 16) (y := pb.1 % 16) (n := 4)
        (by simp only [Nat.reducePow]; omega) (by simp only [Nat.reducePow]; omega)
      simpa using h
    have hcz := contribZ_valid ((ka % 16) ^^^ (pb.1 % 16)) (ka / 16 % 2 + pb.1 / 16 % 2)
      (ka / 32 % 2 + pb.1 / 32 % 2) (ka / 64 + pb.1 / 64)
      (covCorrZ ((ka % 16) &&& (pb.1 % 16)) (kmulZ va pb.2))
      hcov (by omega) (by omega) (by omega)
      (covCorrZ_valid _ _ (kmulZ_valid _ _ hva hpb.2))
    simp only [List.foldl_cons, phiZ_cons]
    rw [ih (fun p hp => hC p (List.mem_cons_of_mem _ hp)) _ (foldl_insertAddZ_valid _ _ hcz hacc)]
    rw [phiZ_foldl_insertAddZ _ _ hcz hacc,
      contribZ_sound _ _ _ _ _ hcov (by omega) (by omega) (by omega)
        (covCorrZ_valid _ _ (kmulZ_valid _ _ hva hpb.2)),
      monValZ_product ka pb.1 va pb.2 hva hpb.2]
    ring

private lemma phiZ_foldl_outer (B : REltZ) (hB : REltZ.Valid B) :
    ∀ (A : REltZ), REltZ.Valid A → ∀ acc : REltZ, REltZ.Valid acc →
    phiZ (A.foldl (fun acc pa => B.foldl (fun acc pb =>
      (contribZ ((pa.1 % 16) ^^^ (pb.1 % 16)) (pa.1 / 16 % 2 + pb.1 / 16 % 2)
        (pa.1 / 32 % 2 + pb.1 / 32 % 2) (pa.1 / 64 + pb.1 / 64)
        (covCorrZ ((pa.1 % 16) &&& (pb.1 % 16)) (kmulZ pa.2 pb.2))).foldl
        (fun a p => insertAddZ a p.1 p.2) acc) acc) acc)
    = phiZ acc + phiZ A * phiZ B := by
  intro A
  induction A with
  | nil => intro _ acc _; simp
  | cons pa A' ih =>
    intro hA acc hacc
    have hpa := hA pa (by simp)
    simp only [List.foldl_cons, phiZ_cons]
    rw [ih (fun p hp => hA p (List.mem_cons_of_mem _ hp)) _
        (rmulZ_foldl_inner_valid pa.1 pa.2 hpa.1 hpa.2 B hB acc hacc)]
    rw [phiZ_foldl_inner pa.1 pa.2 hpa.1 hpa.2 B hB acc hacc]
    ring

private lemma phiZ_rmulZ (A B : REltZ) (hA : REltZ.Valid A) (hB : REltZ.Valid B) :
    phiZ (rmulZ A B) = phiZ A * phiZ B := by
  have h := phiZ_foldl_outer B hB A hA [] (fun _ h0 => by simp at h0)
  simp only [phiZ_nil, zero_add] at h
  exact h

private def rU1Z : REltZ := [(64, oneK16Z)]

private lemma rU1Z_valid : REltZ.Valid rU1Z := by
  intro p hp
  simp only [rU1Z, List.mem_singleton] at hp; rw [hp]
  exact ⟨by norm_num, oneK16Z_valid⟩

private lemma rU1iZ_valid : REltZ.Valid rU1iZ := by
  intro p hp
  simp only [rU1iZ, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨by norm_num, C2HZ_valid⟩
  · exact ⟨by norm_num, kscaleZ_valid _ _ S2HZ_valid⟩

private def isOneREltZ (A : REltZ) : Bool :=
  match A with
  | [(0, v)] => isOneKZ v
  | _ => false

private lemma isOneREltZ_sound (A : REltZ) (h : isOneREltZ A = true) : phiZ A = 1 := by
  cases A with
  | nil => simp [isOneREltZ] at h
  | cons p rest =>
    rcases p with ⟨k, v⟩
    cases rest with
    | nil =>
      rcases k with _ | k'
      · simp only [isOneREltZ] at h
        simp [phiZ, evalKeyZ, scov, isOneKZ_sound g0C v h]
      · simp [isOneREltZ] at h
    | cons _ _ => simp [isOneREltZ] at h

private theorem u1_unitZ : isOneREltZ (rmulZ rU1Z rU1iZ) = true := by decide +kernel

@[simp] lemma star_iVal : star iVal = -iVal := by
  simp [iVal, Complex.star_def, Complex.conj_I]

lemma star_scov (c : ℕ) : star (scov c) = scov c := by
  unfold scov
  split_ifs <;> simp [star_mul', star_sVal]

lemma evalK16_one16 : evalK16 g0C one16 = 1 := by
  simp [one16, evalK16]

lemma phi_rone : phi rone = 1 := by
  rw [rone, phi_rK, evalK16_one16]

lemma phi_rU1 : phi rU1 = u1Val := by
  simp only [rU1, phi_cons, phi_nil, add_zero, evalKey]
  norm_num [evalK16_one16, scov]

lemma phi_rU1i : phi rU1i =
    (evalK16 g0C C2H - iVal * evalK16 g0C S2H) * u1Val := by
  simp only [rU1i, phi_cons, phi_nil, add_zero, evalKey]
  norm_num [evalK16_kscale, scov]
  push_cast
  ring

private lemma phiZ_rU1Z : phiZ rU1Z = u1Val := by
  simp only [rU1Z, phiZ_cons, phiZ_nil, add_zero, evalKeyZ, evalK16Z, oneK16Z,
    evalE8, zeroE8, scov]
  norm_num

private lemma phiZ_rU1iZ : phiZ rU1iZ =
    (evalK16 g0C C2H - iVal * evalK16 g0C S2H) * u1Val := by
  simp only [rU1iZ, phiZ_cons, phiZ_nil, add_zero, evalKeyZ, evalK16Z_kscaleZ,
    C2HZ_eval, S2HZ_eval, scov]
  norm_num
  push_cast
  ring

lemma star_u1Val : star u1Val =
    (evalK16 g0C C2H - iVal * evalK16 g0C S2H) * u1Val := by
  set e2c := evalK16 g0C C2H with he2c
  set e2s := evalK16 g0C S2H with he2s
  have hu : u1Val * ((e2c - iVal * e2s) * u1Val) = 1 := by
    have h1 : phiZ (rmulZ rU1Z rU1iZ) = 1 := isOneREltZ_sound _ u1_unitZ
    rwa [phiZ_rmulZ rU1Z rU1iZ rU1Z_valid rU1iZ_valid, phiZ_rU1Z, phiZ_rU1iZ] at h1
  have hmod : e2c ^ 2 + e2s ^ 2 = 1 := by
    linear_combination hu - (e2c - iVal * e2s) * u1Val_sq + e2s ^ 2 * iVal_sq
  have hconj_sq : (star u1Val) ^ 2 = e2c - iVal * e2s := by
    have h := congrArg star u1Val_sq
    simp only [star_pow, star_add, star_mul', star_evalK16, star_iVal] at h
    rw [h]; ring
  have hn1 : star u1Val * u1Val = 1 := by
    have hns : star u1Val * u1Val = (Complex.normSq u1Val : ℂ) := by
      rw [mul_comm]; exact Complex.mul_conj u1Val
    have h1 : (star u1Val * u1Val) ^ 2 = 1 := by
      rw [mul_pow, hconj_sq, u1Val_sq, ← he2c, ← he2s]
      linear_combination hmod - e2s ^ 2 * iVal_sq
    have h2 : (Complex.normSq u1Val) ^ 2 = 1 := by
      rw [hns] at h1; exact_mod_cast h1
    have h3 : Complex.normSq u1Val = 1 := by
      nlinarith [Complex.normSq_nonneg u1Val]
    rw [hns, h3]; norm_num
  calc star u1Val
      = star u1Val * (u1Val * ((e2c - iVal * e2s) * u1Val)) := by rw [hu]; ring
    _ = (star u1Val * u1Val) * ((e2c - iVal * e2s) * u1Val) := by ring
    _ = (e2c - iVal * e2s) * u1Val := by rw [hn1]; ring

lemma rU1i_canon : ∀ p ∈ rU1i, p.1 < 128 := by
  intro p hp
  simp only [rU1i, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h <;> simp [h]

lemma star_evalKey (k : ℕ) (v : K16) (hk : k < 128) :
    star (evalKey k v)
      = phi (if k / 64 == 1
          then rmul [(k % 64, if k / 16 % 2 == 1 then kscale (-1) v else v)] rU1i
          else [(k % 64, if k / 16 % 2 == 1 then kscale (-1) v else v)]) := by
  have hcov : k % 64 % 16 = k % 16 := by omega
  have hei : k % 64 / 16 % 2 = k / 16 % 2 := by omega
  have he5 : k % 64 / 32 % 2 = k / 32 % 2 := by omega
  have he1 : k % 64 / 64 = 0 := by omega
  have hbase : ∀ w : K16, phi [(k % 64, w)]
      = evalK16 g0C w * scov (k % 16) * iVal ^ (k / 16 % 2) * c5Val ^ (k / 32 % 2) := by
    intro w
    have h0 : phi [(k % 64, w)] = evalKey (k % 64) w := by simp
    rw [h0, evalKey_eq_monVal, hcov, hei, he5, he1]
    simp only [monVal, pow_zero, mul_one]
  have hsingle : ∀ w : K16, ∀ p ∈ [(k % 64, w)], p.1 < 128 := by
    intro w p hp
    simp only [List.mem_singleton] at hp
    subst hp
    show k % 64 < 128
    omega
  have hstar : star (evalKey k v)
      = evalK16 g0C v * scov (k % 16) * (-iVal) ^ (k / 16 % 2) * c5Val ^ (k / 32 % 2)
        * (star u1Val) ^ (k / 64) := by
    rw [evalKey_eq_monVal]
    simp only [monVal, star_mul', star_pow, star_evalK16, star_scov, star_iVal, star_c5Val]
  have h64 : k / 64 = 0 ∨ k / 64 = 1 := by omega
  have h16 : k / 16 % 2 = 0 ∨ k / 16 % 2 = 1 := by omega
  rcases h64 with h64 | h64 <;> rcases h16 with h16 | h16 <;>
    rw [hstar, h64, h16] <;>
    simp only [Nat.reduceBEq, Bool.false_eq_true, ite_false, eq_self_iff_true, ite_true]
  · rw [hbase v, h16]; ring
  · rw [hbase (kscale (-1) v), evalK16_kscale, h16]; push_cast; ring
  · rw [phi_rmul _ _ (hsingle v) rU1i_canon, phi_rU1i, hbase v, h16, star_u1Val]; ring
  · rw [phi_rmul _ _ (hsingle (kscale (-1) v)) rU1i_canon, phi_rU1i,
      hbase (kscale (-1) v), evalK16_kscale, h16, star_u1Val]
    push_cast; ring

theorem phi_rconj (A : RElt) (hA : ∀ p ∈ A, p.1 < 128) :
    phi (rconj A) = star (phi A) := by
  suffices h : ∀ (C : RElt), (∀ p ∈ C, p.1 < 128) → ∀ acc : RElt,
      phi (C.foldl (fun acc p =>
        radd acc (if p.1 / 64 == 1
          then rmul [(p.1 % 64, if p.1 / 16 % 2 == 1 then kscale (-1) p.2 else p.2)] rU1i
          else [(p.1 % 64, if p.1 / 16 % 2 == 1 then kscale (-1) p.2 else p.2)])) acc)
      = phi acc + star (phi C) by
    have h0 := h A hA []
    simp only [phi_nil, zero_add] at h0
    exact h0
  intro C
  induction' C with p C' ih
  · intro _ acc; simp
  · intro hC acc
    simp only [List.foldl_cons, phi_cons, star_add]
    rw [ih (fun q hq => hC q (List.mem_cons_of_mem _ hq)), phi_radd,
      ← star_evalKey p.1 p.2 (hC p (by simp))]
    ring

private lemma star_evalK16Z (v : K16Z) : star (evalK16Z g0C v) = evalK16Z g0C v := by
  simp only [evalK16Z, evalE8, Complex.star_def, map_add, map_mul, map_pow, map_inv₀,
    map_natCast, map_intCast]
  rw [show starRingEnd ℂ g0C = g0C from star_g0C]

private lemma star_evalKeyZ (k : ℕ) (v : K16Z) (hk : k < 128) (hv : v.Valid) :
    star (evalKeyZ k v)
      = phiZ (if k / 64 == 1
          then rmulZ [(k % 64, if k / 16 % 2 == 1 then kscaleZ (-1) v else v)] rU1iZ
          else [(k % 64, if k / 16 % 2 == 1 then kscaleZ (-1) v else v)]) := by
  have hcov : k % 64 % 16 = k % 16 := by omega
  have hei : k % 64 / 16 % 2 = k / 16 % 2 := by omega
  have he5 : k % 64 / 32 % 2 = k / 32 % 2 := by omega
  have he1 : k % 64 / 64 = 0 := by omega
  have hbase : ∀ w : K16Z, phiZ [(k % 64, w)]
      = evalK16Z g0C w * scov (k % 16) * iVal ^ (k / 16 % 2) * c5Val ^ (k / 32 % 2) := by
    intro w
    have h0 : phiZ [(k % 64, w)] = evalKeyZ (k % 64) w := by simp
    rw [h0, evalKeyZ_eq_monValZ, hcov, hei, he5, he1]
    simp only [monValZ, pow_zero, mul_one]
  have hsingle : ∀ w : K16Z, w.Valid → REltZ.Valid [(k % 64, w)] := by
    intro w hw p hp
    simp only [List.mem_singleton] at hp; rw [hp]
    exact ⟨by omega, hw⟩
  have hstar : star (evalKeyZ k v)
      = evalK16Z g0C v * scov (k % 16) * (-iVal) ^ (k / 16 % 2) * c5Val ^ (k / 32 % 2)
        * (star u1Val) ^ (k / 64) := by
    rw [evalKeyZ_eq_monValZ]
    simp only [monValZ, star_mul', star_pow, star_evalK16Z, star_scov, star_iVal, star_c5Val]
  have h64 : k / 64 = 0 ∨ k / 64 = 1 := by omega
  have h16 : k / 16 % 2 = 0 ∨ k / 16 % 2 = 1 := by omega
  rcases h64 with h64 | h64 <;> rcases h16 with h16 | h16 <;>
    rw [hstar, h64, h16] <;>
    simp only [Nat.reduceBEq, Bool.false_eq_true, ite_false, eq_self_iff_true, ite_true]
  · rw [hbase v, h16]; ring
  · rw [hbase (kscaleZ (-1) v), evalK16Z_kscaleZ, h16]; push_cast; ring
  · rw [phiZ_rmulZ _ _ (hsingle v hv) rU1iZ_valid, phiZ_rU1iZ, hbase v, h16, star_u1Val]; ring
  · rw [phiZ_rmulZ _ _ (hsingle (kscaleZ (-1) v) (kscaleZ_valid _ _ hv)) rU1iZ_valid,
      phiZ_rU1iZ, hbase (kscaleZ (-1) v), evalK16Z_kscaleZ, h16, star_u1Val]
    push_cast; ring

private lemma rconjZ_valid (A : REltZ) (hA : REltZ.Valid A) : REltZ.Valid (rconjZ A) := by
  unfold rconjZ
  suffices h : ∀ (C : REltZ), REltZ.Valid C → ∀ acc : REltZ, REltZ.Valid acc →
      REltZ.Valid (C.foldl (fun acc p =>
        raddZ acc (if p.1 / 64 == 1
          then rmulZ [(p.1 % 64, if p.1 / 16 % 2 == 1 then kscaleZ (-1) p.2 else p.2)] rU1iZ
          else [(p.1 % 64, if p.1 / 16 % 2 == 1 then kscaleZ (-1) p.2 else p.2)])) acc) from
    h A hA [] (fun _ h0 => by simp at h0)
  intro C hC acc hacc
  induction C generalizing acc with
  | nil => simpa using hacc
  | cons p C' ih =>
    have hp := hC p (by simp)
    simp only [List.foldl_cons]
    apply ih (fun q hq => hC q (List.mem_cons_of_mem _ hq))
    apply raddZ_valid _ _ hacc
    split_ifs
    · exact rmulZ_valid _ _ (fun q hq => by
        simp only [List.mem_singleton] at hq; rw [hq]
        exact ⟨by omega, kscaleZ_valid _ _ hp.2⟩) rU1iZ_valid
    · exact rmulZ_valid _ _ (fun q hq => by
        simp only [List.mem_singleton] at hq; rw [hq]
        exact ⟨by omega, hp.2⟩) rU1iZ_valid
    · intro q hq; simp only [List.mem_singleton] at hq; rw [hq]
      exact ⟨by omega, kscaleZ_valid _ _ hp.2⟩
    · intro q hq; simp only [List.mem_singleton] at hq; rw [hq]
      exact ⟨by omega, hp.2⟩

private lemma phiZ_rconjZ (A : REltZ) (hA : REltZ.Valid A) :
    phiZ (rconjZ A) = star (phiZ A) := by
  suffices h : ∀ (C : REltZ), REltZ.Valid C → ∀ acc : REltZ, REltZ.Valid acc →
      phiZ (C.foldl (fun acc p =>
        raddZ acc (if p.1 / 64 == 1
          then rmulZ [(p.1 % 64, if p.1 / 16 % 2 == 1 then kscaleZ (-1) p.2 else p.2)] rU1iZ
          else [(p.1 % 64, if p.1 / 16 % 2 == 1 then kscaleZ (-1) p.2 else p.2)])) acc)
      = phiZ acc + star (phiZ C) by
    have h0 := h A hA [] (fun _ h0 => by simp at h0)
    simp only [phiZ_nil, zero_add] at h0
    exact h0
  intro C
  induction C with
  | nil => intro _ acc _; simp
  | cons p C' ih =>
    intro hC acc hacc
    have hp := hC p (by simp)
    have hbranch : REltZ.Valid (if p.1 / 64 == 1
        then rmulZ [(p.1 % 64, if p.1 / 16 % 2 == 1 then kscaleZ (-1) p.2 else p.2)] rU1iZ
        else [(p.1 % 64, if p.1 / 16 % 2 == 1 then kscaleZ (-1) p.2 else p.2)]) := by
      split_ifs
      · exact rmulZ_valid _ _ (fun q hq => by
          simp only [List.mem_singleton] at hq; rw [hq]
          exact ⟨by omega, kscaleZ_valid _ _ hp.2⟩) rU1iZ_valid
      · exact rmulZ_valid _ _ (fun q hq => by
          simp only [List.mem_singleton] at hq; rw [hq]
          exact ⟨by omega, hp.2⟩) rU1iZ_valid
      · intro q hq; simp only [List.mem_singleton] at hq; rw [hq]
        exact ⟨by omega, kscaleZ_valid _ _ hp.2⟩
      · intro q hq; simp only [List.mem_singleton] at hq; rw [hq]
        exact ⟨by omega, hp.2⟩
    simp only [List.foldl_cons, phiZ_cons, star_add]
    rw [ih (fun q hq => hC q (List.mem_cons_of_mem _ hq)) _ (raddZ_valid _ _ hacc hbranch),
      phiZ_raddZ _ _ hacc hbranch, ← star_evalKeyZ p.1 p.2 hp.1 hp.2]
    ring

private lemma insertAdd_canon (acc : RElt) (k : ℕ) (v : K16)
    (hacc : ∀ p ∈ acc, p.1 < 128) (hk : k < 128) :
    ∀ p ∈ insertAdd acc k v, p.1 < 128 := by
  induction acc with
  | nil =>
    intro p hp
    simp only [insertAdd] at hp
    split_ifs at hp
    · simp at hp
    · simp only [List.mem_singleton] at hp; rw [hp]; exact hk
  | cons q rest ih =>
    rcases q with ⟨k', v'⟩
    have hmem_head : (k', v') ∈ (k', v') :: rest := by simp
    have hrest : ∀ r ∈ rest, r.1 < 128 := fun r hr => hacc r (List.mem_cons_of_mem _ hr)
    intro p hp
    simp only [insertAdd] at hp
    split_ifs at hp
    · exact hacc p (by simpa using hp)
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | rfl | hp
      · exact hk
      · exact hacc (k', v') hmem_head
      · exact hrest p hp
    · exact hrest p hp
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hk
      · exact hrest p hp
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hacc (k', v') hmem_head
      · exact ih hrest p hp

private lemma foldl_insertAdd_canon (L : List (ℕ × K16)) (acc : RElt)
    (hL : ∀ p ∈ L, p.1 < 128) (hacc : ∀ p ∈ acc, p.1 < 128) :
    ∀ p ∈ L.foldl (fun a p => insertAdd a p.1 p.2) acc, p.1 < 128 := by
  induction L generalizing acc with
  | nil => simpa using hacc
  | cons q L' ih =>
    simp only [List.foldl_cons]
    exact ih (insertAdd acc q.1 q.2) (fun r hr => hL r (List.mem_cons_of_mem _ hr))
      (insertAdd_canon acc q.1 q.2 hacc (hL q (by simp)))

private lemma radd_canon (A B : RElt)
    (hA : ∀ p ∈ A, p.1 < 128) (hB : ∀ p ∈ B, p.1 < 128) :
    ∀ p ∈ radd A B, p.1 < 128 :=
  foldl_insertAdd_canon B A hB hA

private lemma rneg_canon (A : RElt) (hA : ∀ p ∈ A, p.1 < 128) :
    ∀ p ∈ rneg A, p.1 < 128 := by
  intro p hp
  simp only [rneg, List.mem_map] at hp
  rcases hp with ⟨q, hq, rfl⟩
  exact hA q hq

private lemma red2_bounds (cov ei e5 e1 : ℕ) (c : K16)
    (hcov : cov < 16) (hei : ei < 4) (he5 : e5 < 3) (he1 : e1 < 2) :
    let t := red2 (cov, ei, e5, e1, c)
    t.1 < 16 ∧ t.2.1 < 2 ∧ t.2.2.1 < 3 ∧ t.2.2.2.1 < 2 := by
  dsimp only [red2]
  split_ifs <;> dsimp only <;> exact ⟨hcov, by omega, he5, he1⟩

private lemma red3_canon (t : ℕ × ℕ × ℕ × ℕ × K16)
    (hcov : t.1 < 16) (hei : t.2.1 < 2) (he5 : t.2.2.1 < 3) (he1 : t.2.2.2.1 < 2) :
    ∀ p ∈ red3 t, p.1 < 128 := by
  rcases t with ⟨cov, ei, e5, e1, c⟩
  dsimp at hcov hei he5 he1
  intro p hp
  simp only [red3] at hp
  split_ifs at hp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp only [encKey] <;> omega
  · simp only [List.mem_singleton] at hp; rw [hp]
    simp only [encKey]; omega

private lemma contrib_canon (cov ei e5 e1 : ℕ) (c : K16)
    (hcov : cov < 16) (hei : ei < 3) (he5 : e5 < 3) (he1 : e1 < 3) :
    ∀ p ∈ contrib cov ei e5 e1 c, p.1 < 128 := by
  intro p hp
  simp only [contrib, red1] at hp
  split_ifs at hp
  · simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_append] at hp
    rcases hp with hp | hp
    · obtain ⟨b1, b2, b3, b4⟩ := red2_bounds cov ei e5 (e1 - 2) (kmul c C2H)
        hcov (by omega) he5 (by omega)
      exact red3_canon _ b1 b2 b3 b4 p hp
    · obtain ⟨b1, b2, b3, b4⟩ := red2_bounds cov (ei + 1) e5 (e1 - 2) (kmul c S2H)
        hcov (by omega) he5 (by omega)
      exact red3_canon _ b1 b2 b3 b4 p hp
  · simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil] at hp
    obtain ⟨b1, b2, b3, b4⟩ := red2_bounds cov ei e5 e1 c
      hcov (by omega) he5 (by omega)
    exact red3_canon _ b1 b2 b3 b4 p hp

private lemma rmul_foldl_inner_canon (ka : ℕ) (va : K16) (hka : ka < 128) :
    ∀ (C : RElt), (∀ p ∈ C, p.1 < 128) → ∀ acc : RElt, (∀ p ∈ acc, p.1 < 128) →
    ∀ p ∈ C.foldl (fun acc pb =>
      (contrib ((ka % 16) ^^^ (pb.1 % 16)) (ka / 16 % 2 + pb.1 / 16 % 2)
        (ka / 32 % 2 + pb.1 / 32 % 2) (ka / 64 + pb.1 / 64)
        (covCorr ((ka % 16) &&& (pb.1 % 16)) (kmul va pb.2))).foldl
        (fun a p => insertAdd a p.1 p.2) acc) acc, p.1 < 128 := by
  intro C hC acc hacc
  induction C generalizing acc with
  | nil => simpa using hacc
  | cons pb C' ih =>
    have hpb : pb.1 < 128 := hC pb (by simp)
    have hcov : (ka % 16) ^^^ (pb.1 % 16) < 16 := by
      have h := Nat.xor_lt_two_pow (x := ka % 16) (y := pb.1 % 16) (n := 4)
        (by simp only [Nat.reducePow]; omega) (by simp only [Nat.reducePow]; omega)
      simpa using h
    simp only [List.foldl_cons]
    refine ih (fun r hr => hC r (List.mem_cons_of_mem _ hr)) _ ?_
    refine foldl_insertAdd_canon _ _ ?_ hacc
    exact contrib_canon ((ka % 16) ^^^ (pb.1 % 16)) (ka / 16 % 2 + pb.1 / 16 % 2)
      (ka / 32 % 2 + pb.1 / 32 % 2) (ka / 64 + pb.1 / 64) _ hcov (by omega) (by omega) (by omega)

private lemma rmul_canon (A B : RElt)
    (hA : ∀ p ∈ A, p.1 < 128) (hB : ∀ p ∈ B, p.1 < 128) :
    ∀ p ∈ rmul A B, p.1 < 128 := by
  unfold rmul
  suffices h : ∀ (L : RElt), (∀ p ∈ L, p.1 < 128) → ∀ acc : RElt, (∀ p ∈ acc, p.1 < 128) →
      ∀ p ∈ L.foldl (fun acc pa => B.foldl (fun acc pb =>
        (contrib ((pa.1 % 16) ^^^ (pb.1 % 16)) (pa.1 / 16 % 2 + pb.1 / 16 % 2)
          (pa.1 / 32 % 2 + pb.1 / 32 % 2) (pa.1 / 64 + pb.1 / 64)
          (covCorr ((pa.1 % 16) &&& (pb.1 % 16)) (kmul pa.2 pb.2))).foldl
          (fun a p => insertAdd a p.1 p.2) acc) acc) acc, p.1 < 128 from
    h A hA [] (fun _ h0 => by simp at h0)
  intro L hL acc hacc
  induction L generalizing acc with
  | nil => simpa using hacc
  | cons pa L' ih =>
    have hpa : pa.1 < 128 := hL pa (by simp)
    simp only [List.foldl_cons]
    exact ih (fun r hr => hL r (List.mem_cons_of_mem _ hr)) _
      (rmul_foldl_inner_canon pa.1 pa.2 hpa B hB acc hacc)

private lemma rconj_canon (A : RElt) (hA : ∀ p ∈ A, p.1 < 128) :
    ∀ p ∈ rconj A, p.1 < 128 := by
  unfold rconj
  suffices h : ∀ (C : RElt), (∀ p ∈ C, p.1 < 128) → ∀ acc : RElt, (∀ p ∈ acc, p.1 < 128) →
      ∀ p ∈ C.foldl (fun acc p =>
        radd acc (if p.1 / 64 == 1
          then rmul [(p.1 % 64, if p.1 / 16 % 2 == 1 then kscale (-1) p.2 else p.2)] rU1i
          else [(p.1 % 64, if p.1 / 16 % 2 == 1 then kscale (-1) p.2 else p.2)])) acc, p.1 < 128 from
    h A hA [] (fun _ h0 => by simp at h0)
  intro C hC acc hacc
  induction C generalizing acc with
  | nil => simpa using hacc
  | cons p C' ih =>
    simp only [List.foldl_cons]
    apply ih (fun q hq => hC q (List.mem_cons_of_mem _ hq))
    apply radd_canon _ _ hacc
    split_ifs
    · exact rmul_canon _ _ (fun q hq => by
        simp only [List.mem_singleton] at hq; rw [hq]; omega) rU1i_canon
    · exact rmul_canon _ _ (fun q hq => by
        simp only [List.mem_singleton] at hq; rw [hq]; omega) rU1i_canon
    · intro q hq; simp only [List.mem_singleton] at hq; rw [hq]; omega
    · intro q hq; simp only [List.mem_singleton] at hq; rw [hq]; omega

private lemma zeta_canon : ∀ p ∈ zeta, p.1 < 128 := by
  intro p hp
  simp only [zeta, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num

private lemma rone_canon : ∀ p ∈ rone, p.1 < 128 := by
  intro p hp; simp only [rone, rK, List.mem_singleton] at hp; rw [hp]; norm_num

private lemma zpow_canon_all_nat (n : ℕ) : ∀ p ∈ zpow n, p.1 < 128 := by
  induction n with
  | zero => exact rone_canon
  | succ k ih => exact rmul_canon (zpow k) zeta ih zeta_canon

private lemma rS1S5_canon : ∀ p ∈ rS1S5, p.1 < 128 := by
  intro p hp
  simp only [rS1S5, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

private lemma rS5_canon : ∀ p ∈ rS5, p.1 < 128 := by
  intro p hp
  simp only [rS5, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

private lemma rP1_canon : ∀ p ∈ rP1, p.1 < 128 := by
  refine rmul_canon _ _ ?_ rS1S5_canon
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

private lemma rP3_canon : ∀ p ∈ rP3, p.1 < 128 := by
  intro p hp
  simp only [rP3, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

private lemma rX31c_canon : ∀ p ∈ rX31c, p.1 < 128 := by
  intro p hp
  simp only [rX31c, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

private lemma rX15_canon : ∀ p ∈ rX15, p.1 < 128 := by
  intro p hp
  simp only [rX15, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> norm_num

private lemma rU1_canon : ∀ p ∈ rU1, p.1 < 128 := by
  intro p hp; simp only [rU1, List.mem_singleton] at hp; rw [hp]; norm_num

private lemma rSQ_canon (k : ℕ) : ∀ p ∈ rSQ k, p.1 < 128 := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k'
  · intro p hp; simp only [rSQ, List.mem_singleton] at hp; rw [hp]; norm_num
  · intro p hp; simp only [rSQ, List.mem_singleton] at hp; rw [hp]; norm_num
  · intro p hp; simp only [rSQ, List.mem_singleton] at hp; rw [hp]; norm_num
  · intro p hp; simp only [rSQ, List.mem_singleton] at hp; rw [hp]; norm_num
  · intro p hp; simp only [rSQ, List.mem_singleton] at hp; rw [hp]; norm_num
  · exact rS5_canon
  · intro p hp; simp only [rSQ, List.mem_singleton] at hp; rw [hp]; norm_num
  · refine rmul_canon _ _ (fun p hp => ?_) rS5_canon
    simp only [rK, List.mem_singleton] at hp; rw [hp]; norm_num
  · intro p hp; simp only [rSQ, List.mem_singleton] at hp; rw [hp]; norm_num
  · intro p hp; simp only [rSQ, List.mem_singleton] at hp; rw [hp]; norm_num
  · intro p hp; simp only [rSQ, List.mem_singleton] at hp; rw [hp]; norm_num
  · intro p hp; simp only [rSQ, List.mem_singleton] at hp; rw [hp]; norm_num

private lemma rUPH_canon (k : ℕ) : ∀ p ∈ rUPH k, p.1 < 128 := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k'
  · exact rone_canon
  · exact rU1_canon
  · exact zpow_canon_all_nat 7
  · exact rmul_canon _ _ rX31c_canon rU1_canon
  · exact rone_canon
  · exact rmul_canon _ _ rX15_canon rU1_canon
  · exact zpow_canon_all_nat 9
  · exact rmul_canon _ _ rP1_canon rU1_canon
  · exact zpow_canon_all_nat 10
  · exact rmul_canon _ _ rP3_canon (rmul_canon _ _ rX31c_canon rU1_canon)
  · exact zpow_canon_all_nat 9
  · simp only [rUPH]
    exact rneg_canon _ (rmul_canon _ _ rP1_canon (rmul_canon _ _ rX15_canon rU1_canon))

private lemma rZ_canon_all (k : ℕ) : ∀ p ∈ rZ k, p.1 < 128 :=
  rmul_canon (rSQ k) (rUPH k) (rSQ_canon k) (rUPH_canon k)

private lemma rZB_canon_all (k : ℕ) : ∀ p ∈ rZB k, p.1 < 128 :=
  rconj_canon (rZ k) (rZ_canon_all k)

def Oab (a b : ℕ) : RElt :=
  (List.range 12).foldl (fun acc j =>
    radd acc (rmul (rmul (rZB j) (rZ ((j + 12 - a) % 12)))
      (zpow (((j + 12 - a) % 12 * b) % 12)))) []

def Ocab (a b : ℕ) : RElt :=
  (List.range 12).foldl (fun acc j =>
    radd acc (rmul (rconj (rmul (rZB j) (rZ ((j + 12 - a) % 12))))
      (zpow ((12 - ((j + 12 - a) % 12 * b) % 12) % 12)))) []

theorem zpow_canon_all :
    ((List.range 13).all fun n =>
      (zpow n).all fun p => decide (p.1 < 128)) = true := by
  rw [List.all_eq_true]; intro n _
  rw [List.all_eq_true]; intro p hp
  exact decide_eq_true (zpow_canon_all_nat n p hp)

theorem T_canon_all :
    ((List.range 12).all fun j => (List.range 12).all fun j' =>
      (rmul (rZB j) (rZ j')).all fun p => decide (p.1 < 128)) = true := by
  rw [List.all_eq_true]; intro j _
  rw [List.all_eq_true]; intro j' _
  rw [List.all_eq_true]; intro p hp
  exact decide_eq_true (rmul_canon _ _ (rZB_canon_all j) (rZ_canon_all j') p hp)

theorem Oab_canon_all :
    ((List.range 12).all fun a => (List.range 12).all fun b =>
      (Oab a b).all fun p => decide (p.1 < 128)) = true := by
  rw [List.all_eq_true]; intro a _
  rw [List.all_eq_true]; intro b _
  rw [List.all_eq_true]; intro p hp
  apply decide_eq_true
  unfold Oab at hp
  suffices h : ∀ (L : List ℕ) (acc : RElt), (∀ q ∈ acc, q.1 < 128) →
      ∀ q ∈ L.foldl (fun acc j =>
        radd acc (rmul (rmul (rZB j) (rZ ((j + 12 - a) % 12)))
          (zpow (((j + 12 - a) % 12 * b) % 12)))) acc, q.1 < 128 from
    h (List.range 12) [] (fun _ h0 => by simp at h0) p hp
  intro L acc hacc
  induction L generalizing acc with
  | nil => simpa using hacc
  | cons j L' ih =>
    simp only [List.foldl_cons]
    refine ih _ (radd_canon _ _ hacc (rmul_canon _ _
      (rmul_canon _ _ (rZB_canon_all j) (rZ_canon_all _)) (zpow_canon_all_nat _)))

/-! ## 6. The SIC-POVM fiducial -/

noncomputable def psi : Fin 12 → ℂ := fun k => phi (rZ k.val)

theorem rZ_keys_canon :
    ((List.range 12).all fun k =>
      (rZ k).all (fun p => decide (p.1 < 128)) &&
      (rZB k).all (fun p => decide (p.1 < 128))) = true := by
  rw [List.all_eq_true]; intro k _
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  exact ⟨fun p hp => decide_eq_true (rZ_canon_all k p hp),
         fun p hp => decide_eq_true (rZB_canon_all k p hp)⟩

lemma rZ_canon {k : ℕ} (_hk : k < 12) : ∀ p ∈ rZ k, p.1 < 128 := rZ_canon_all k
lemma rZB_canon {k : ℕ} (_hk : k < 12) : ∀ p ∈ rZB k, p.1 < 128 := rZB_canon_all k

private def RSZ : K16Z := kmulZ RHOZ ID5VZ
private def rS5Z : REltZ :=
  [(2, kmulZ (kmulZ RSZ IN1VZ) OA5Z), (34, kscaleZ 2 (kmulZ RSZ IN1VZ))]
private def rS1S5Z : REltZ :=
  [(0, kmulZ RSZ OA5Z), (32, kscaleZ 2 RSZ)]
private def W3Z : K16Z := kmulZ (kmulZ C3WZ IN15Z) RSZ
private def zetaZ : REltZ :=
  reduceREltZ [(0, div2Z (kmulZ W3Z OA5Z)), (16, div2Z oneK16Z), (32, W3Z)]

private def zpowZ0  : REltZ := roneZ
private def zpowZ1  : REltZ := zetaZ
private def zpowZ2  : REltZ := reduceREltZ (rmulZ zpowZ1 zpowZ1)
private def zpowZ3  : REltZ := reduceREltZ (rmulZ zpowZ2 zpowZ1)
private def zpowZ4  : REltZ := reduceREltZ (rmulZ zpowZ2 zpowZ2)
private def zpowZ5  : REltZ := reduceREltZ (rmulZ zpowZ4 zpowZ1)
private def zpowZ6  : REltZ := reduceREltZ (rmulZ zpowZ3 zpowZ3)
private def zpowZ7  : REltZ := reduceREltZ (rmulZ zpowZ6 zpowZ1)
private def zpowZ8  : REltZ := reduceREltZ (rmulZ zpowZ4 zpowZ4)
private def zpowZ9  : REltZ := reduceREltZ (rmulZ zpowZ6 zpowZ3)
private def zpowZ10 : REltZ := reduceREltZ (rmulZ zpowZ8 zpowZ2)
private def zpowZ11 : REltZ := reduceREltZ (rmulZ zpowZ8 zpowZ3)
private def zpowZ12 : REltZ := reduceREltZ (rmulZ zpowZ6 zpowZ6)

private def zpowZ : ℕ → REltZ
  | 0 => zpowZ0 | 1 => zpowZ1 | 2 => zpowZ2 | 3 => zpowZ3 | 4 => zpowZ4 | 5 => zpowZ5
  | 6 => zpowZ6 | 7 => zpowZ7 | 8 => zpowZ8 | 9 => zpowZ9 | 10 => zpowZ10 | 11 => zpowZ11
  | _ => zpowZ12

private def rP1Z : REltZ :=
  reduceREltZ (rmulZ [(0, REP1Z), (16, IMP1Z)] rS1S5Z)
private def rP3Z : REltZ := [(12, REP3Z), (28, IMP3Z)]
private def rX31cZ : REltZ := [(6, REX31Z), (22, kscaleZ (-1) IMX31Z)]
private def rX15Z : REltZ :=
  [(0, X15RAZ), (16, X15IAZ), (32, X15RBZ), (48, X15IBZ)]

private def rSQZ : ℕ → REltZ
  | 0 => [(1, oneK16Z)]
  | 1 => [(2, oneK16Z)]
  | 2 => [(1, kmulZ CM2Z IN0VZ)]
  | 3 => [(4, oneK16Z)]
  | 4 => [(1, kmulZ CM4Z IN0VZ)]
  | 5 => rS5Z
  | 6 => [(1, kmulZ CM6Z IN0VZ)]
  | 7 => rmulZ [(0, kmulZ CM7Z IN5VZ)] rS5Z
  | 8 => [(1, kmulZ CM8Z IN0VZ)]
  | 9 => [(8, oneK16Z)]
  | 10 => [(1, kmulZ CM10Z IN0VZ)]
  | _ => [(2, kmulZ CM11Z IN1VZ)]

private def rUPHZ : ℕ → REltZ
  | 0 => roneZ
  | 1 => rU1Z
  | 2 => zpowZ 7
  | 3 => rmulZ rX31cZ rU1Z
  | 4 => roneZ
  | 5 => rmulZ rX15Z rU1Z
  | 6 => zpowZ 9
  | 7 => rmulZ rP1Z rU1Z
  | 8 => zpowZ 10
  | 9 => rmulZ rP3Z (rmulZ rX31cZ rU1Z)
  | 10 => zpowZ 9
  | _ => rnegZ (rmulZ rP1Z (rmulZ rX15Z rU1Z))

private def rZZ (k : ℕ) : REltZ := reduceREltZ (rmulZ (rSQZ k) (rUPHZ k))
private def rZBZ (k : ℕ) : REltZ := reduceREltZ (rconjZ (rZZ k))

private lemma RSZ_valid : RSZ.Valid := kmulZ_valid _ _ RHOZ_valid ID5VZ_valid
private lemma RSZ_eval : evalK16Z g0C RSZ = evalK16 g0C RS := by
  rw [RSZ, RS, evalK16Z_kmulZ RHOZ ID5VZ RHOZ_valid ID5VZ_valid,
      evalK16_kmul, RHOZ_eval, ID5VZ_eval]

private lemma W3Z_valid : W3Z.Valid :=
  kmulZ_valid _ _ (kmulZ_valid _ _ C3WZ_valid IN15Z_valid) RSZ_valid

private lemma W3Z_eval : evalK16Z g0C W3Z = evalK16 g0C W3 := by
  rw [W3Z, W3, evalK16Z_kmulZ (kmulZ C3WZ IN15Z) RSZ
        (kmulZ_valid _ _ C3WZ_valid IN15Z_valid) RSZ_valid,
      evalK16Z_kmulZ C3WZ IN15Z C3WZ_valid IN15Z_valid,
      evalK16_kmul, evalK16_kmul, C3WZ_eval, IN15Z_eval, RSZ_eval]

private lemma rS1S5Z_valid : REltZ.Valid rS1S5Z := by
  intro p hp
  simp only [rS1S5Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨by norm_num, kmulZ_valid _ _ RSZ_valid OA5Z_valid⟩
  · exact ⟨by norm_num, kscaleZ_valid _ _ RSZ_valid⟩

private lemma rS1S5Z_phi : phiZ rS1S5Z = phi rS1S5 := by
  simp only [rS1S5Z, rS1S5, phiZ_cons, phiZ_nil, phi_cons, phi_nil, add_zero, evalKeyZ, evalKey]
  rw [evalK16Z_kmulZ RSZ OA5Z RSZ_valid OA5Z_valid, evalK16Z_kscaleZ,
      evalK16_kmul, evalK16_kscale, RSZ_eval, OA5Z_eval]
  norm_num [scov_0]
  try ring

private lemma rS5Z_valid : REltZ.Valid rS5Z := by
  intro p hp
  simp only [rS5Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨by norm_num, kmulZ_valid _ _ (kmulZ_valid _ _ RSZ_valid IN1VZ_valid) OA5Z_valid⟩
  · exact ⟨by norm_num, kscaleZ_valid _ _ (kmulZ_valid _ _ RSZ_valid IN1VZ_valid)⟩

private lemma rS5Z_phi : phiZ rS5Z = phi rS5 := by
  simp only [rS5Z, rS5, phiZ_cons, phiZ_nil, phi_cons, phi_nil, add_zero, evalKeyZ, evalKey]
  rw [evalK16Z_kmulZ (kmulZ RSZ IN1VZ) OA5Z (kmulZ_valid _ _ RSZ_valid IN1VZ_valid) OA5Z_valid,
      evalK16Z_kscaleZ, evalK16Z_kmulZ RSZ IN1VZ RSZ_valid IN1VZ_valid,
      evalK16_kmul, evalK16_kscale, evalK16_kmul, RSZ_eval, IN1VZ_eval, OA5Z_eval]
  norm_num [scov_2]
  try ring

private lemma zetaZ_valid : REltZ.Valid zetaZ := by
  refine reduceREltZ_valid _ ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨by norm_num, div2Z_valid _ (kmulZ_valid _ _ W3Z_valid OA5Z_valid)⟩
  · exact ⟨by norm_num, div2Z_valid _ oneK16Z_valid⟩
  · exact ⟨by norm_num, W3Z_valid⟩

private lemma zetaZ_phi : phiZ zetaZ = phi zeta := by
  have hv : REltZ.Valid [(0, div2Z (kmulZ W3Z OA5Z)), (16, div2Z oneK16Z), (32, W3Z)] := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨by norm_num, div2Z_valid _ (kmulZ_valid _ _ W3Z_valid OA5Z_valid)⟩
    · exact ⟨by norm_num, div2Z_valid _ oneK16Z_valid⟩
    · exact ⟨by norm_num, W3Z_valid⟩
  rw [zetaZ, phiZ_reduceREltZ _ hv]
  simp only [zeta, phiZ_cons, phiZ_nil, phi_cons, phi_nil, add_zero, evalKeyZ, evalKey]
  rw [evalK16Z_div2Z, evalK16Z_kmulZ W3Z OA5Z W3Z_valid OA5Z_valid, evalK16Z_div2Z,
      evalK16_kscale, evalK16_kmul, evalK16_kscale, W3Z_eval, OA5Z_eval, evalK16_one16]
  have honeZ : evalK16Z g0C oneK16Z = 1 := by
    simp [evalK16Z, oneK16Z, evalE8, zeroE8]
  rw [honeZ]
  norm_num [scov_0]
  try ring

private lemma roneZ_valid : REltZ.Valid roneZ := by
  intro p hp; simp only [roneZ, rKZ, List.mem_singleton] at hp; rw [hp]
  exact ⟨by norm_num, oneK16Z_valid⟩

private lemma roneZ_phi : phiZ roneZ = 1 := by
  simp [roneZ, rKZ, phiZ, evalKeyZ, evalK16Z, oneK16Z, evalE8, zeroE8, scov]

private lemma zpowZ0_valid  : REltZ.Valid zpowZ0  := roneZ_valid
private lemma zpowZ1_valid  : REltZ.Valid zpowZ1  := zetaZ_valid
private lemma zpowZ2_valid  : REltZ.Valid zpowZ2  := reduceREltZ_valid _ (rmulZ_valid _ _ zpowZ1_valid zpowZ1_valid)
private lemma zpowZ3_valid  : REltZ.Valid zpowZ3  := reduceREltZ_valid _ (rmulZ_valid _ _ zpowZ2_valid zpowZ1_valid)
private lemma zpowZ4_valid  : REltZ.Valid zpowZ4  := reduceREltZ_valid _ (rmulZ_valid _ _ zpowZ2_valid zpowZ2_valid)
private lemma zpowZ5_valid  : REltZ.Valid zpowZ5  := reduceREltZ_valid _ (rmulZ_valid _ _ zpowZ4_valid zpowZ1_valid)
private lemma zpowZ6_valid  : REltZ.Valid zpowZ6  := reduceREltZ_valid _ (rmulZ_valid _ _ zpowZ3_valid zpowZ3_valid)
private lemma zpowZ7_valid  : REltZ.Valid zpowZ7  := reduceREltZ_valid _ (rmulZ_valid _ _ zpowZ6_valid zpowZ1_valid)
private lemma zpowZ8_valid  : REltZ.Valid zpowZ8  := reduceREltZ_valid _ (rmulZ_valid _ _ zpowZ4_valid zpowZ4_valid)
private lemma zpowZ9_valid  : REltZ.Valid zpowZ9  := reduceREltZ_valid _ (rmulZ_valid _ _ zpowZ6_valid zpowZ3_valid)
private lemma zpowZ10_valid : REltZ.Valid zpowZ10 := reduceREltZ_valid _ (rmulZ_valid _ _ zpowZ8_valid zpowZ2_valid)
private lemma zpowZ11_valid : REltZ.Valid zpowZ11 := reduceREltZ_valid _ (rmulZ_valid _ _ zpowZ8_valid zpowZ3_valid)
private lemma zpowZ12_valid : REltZ.Valid zpowZ12 := reduceREltZ_valid _ (rmulZ_valid _ _ zpowZ6_valid zpowZ6_valid)

private lemma zpowZ_valid (n : ℕ) : REltZ.Valid (zpowZ n) := by
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n'
  · exact zpowZ0_valid
  · exact zpowZ1_valid
  · exact zpowZ2_valid
  · exact zpowZ3_valid
  · exact zpowZ4_valid
  · exact zpowZ5_valid
  · exact zpowZ6_valid
  · exact zpowZ7_valid
  · exact zpowZ8_valid
  · exact zpowZ9_valid
  · exact zpowZ10_valid
  · exact zpowZ11_valid
  · dsimp only [zpowZ]; exact zpowZ12_valid

private lemma zpowZ0_pow  : phiZ zpowZ0  = (phi zeta) ^ 0  := by rw [zpowZ0, roneZ_phi, pow_zero]
private lemma zpowZ1_pow  : phiZ zpowZ1  = (phi zeta) ^ 1  := by rw [zpowZ1, zetaZ_phi, pow_one]
private lemma zpowZ2_pow  : phiZ zpowZ2  = (phi zeta) ^ 2  := by
  rw [zpowZ2, phiZ_reduceREltZ _ (rmulZ_valid _ _ zpowZ1_valid zpowZ1_valid),
      phiZ_rmulZ _ _ zpowZ1_valid zpowZ1_valid, zpowZ1_pow]; ring
private lemma zpowZ3_pow  : phiZ zpowZ3  = (phi zeta) ^ 3  := by
  rw [zpowZ3, phiZ_reduceREltZ _ (rmulZ_valid _ _ zpowZ2_valid zpowZ1_valid),
      phiZ_rmulZ _ _ zpowZ2_valid zpowZ1_valid, zpowZ2_pow, zpowZ1_pow]; ring
private lemma zpowZ4_pow  : phiZ zpowZ4  = (phi zeta) ^ 4  := by
  rw [zpowZ4, phiZ_reduceREltZ _ (rmulZ_valid _ _ zpowZ2_valid zpowZ2_valid),
      phiZ_rmulZ _ _ zpowZ2_valid zpowZ2_valid, zpowZ2_pow]; ring
private lemma zpowZ5_pow  : phiZ zpowZ5  = (phi zeta) ^ 5  := by
  rw [zpowZ5, phiZ_reduceREltZ _ (rmulZ_valid _ _ zpowZ4_valid zpowZ1_valid),
      phiZ_rmulZ _ _ zpowZ4_valid zpowZ1_valid, zpowZ4_pow, zpowZ1_pow]; ring
private lemma zpowZ6_pow  : phiZ zpowZ6  = (phi zeta) ^ 6  := by
  rw [zpowZ6, phiZ_reduceREltZ _ (rmulZ_valid _ _ zpowZ3_valid zpowZ3_valid),
      phiZ_rmulZ _ _ zpowZ3_valid zpowZ3_valid, zpowZ3_pow]; ring
private lemma zpowZ7_pow  : phiZ zpowZ7  = (phi zeta) ^ 7  := by
  rw [zpowZ7, phiZ_reduceREltZ _ (rmulZ_valid _ _ zpowZ6_valid zpowZ1_valid),
      phiZ_rmulZ _ _ zpowZ6_valid zpowZ1_valid, zpowZ6_pow, zpowZ1_pow]; ring
private lemma zpowZ8_pow  : phiZ zpowZ8  = (phi zeta) ^ 8  := by
  rw [zpowZ8, phiZ_reduceREltZ _ (rmulZ_valid _ _ zpowZ4_valid zpowZ4_valid),
      phiZ_rmulZ _ _ zpowZ4_valid zpowZ4_valid, zpowZ4_pow]; ring
private lemma zpowZ9_pow  : phiZ zpowZ9  = (phi zeta) ^ 9  := by
  rw [zpowZ9, phiZ_reduceREltZ _ (rmulZ_valid _ _ zpowZ6_valid zpowZ3_valid),
      phiZ_rmulZ _ _ zpowZ6_valid zpowZ3_valid, zpowZ6_pow, zpowZ3_pow]; ring
private lemma zpowZ10_pow : phiZ zpowZ10 = (phi zeta) ^ 10 := by
  rw [zpowZ10, phiZ_reduceREltZ _ (rmulZ_valid _ _ zpowZ8_valid zpowZ2_valid),
      phiZ_rmulZ _ _ zpowZ8_valid zpowZ2_valid, zpowZ8_pow, zpowZ2_pow]; ring
private lemma zpowZ11_pow : phiZ zpowZ11 = (phi zeta) ^ 11 := by
  rw [zpowZ11, phiZ_reduceREltZ _ (rmulZ_valid _ _ zpowZ8_valid zpowZ3_valid),
      phiZ_rmulZ _ _ zpowZ8_valid zpowZ3_valid, zpowZ8_pow, zpowZ3_pow]; ring
private lemma zpowZ12_pow : phiZ zpowZ12 = (phi zeta) ^ 12 := by
  rw [zpowZ12, phiZ_reduceREltZ _ (rmulZ_valid _ _ zpowZ6_valid zpowZ6_valid),
      phiZ_rmulZ _ _ zpowZ6_valid zpowZ6_valid, zpowZ6_pow]; ring

private lemma zpowZ_pow {n : ℕ} (hn : n < 13) : phiZ (zpowZ n) = (phi zeta) ^ n := by
  interval_cases n
  · exact zpowZ0_pow
  · exact zpowZ1_pow
  · exact zpowZ2_pow
  · exact zpowZ3_pow
  · exact zpowZ4_pow
  · exact zpowZ5_pow
  · exact zpowZ6_pow
  · exact zpowZ7_pow
  · exact zpowZ8_pow
  · exact zpowZ9_pow
  · exact zpowZ10_pow
  · exact zpowZ11_pow
  · exact zpowZ12_pow

private lemma rP1Z_valid : REltZ.Valid rP1Z := by
  refine reduceREltZ_valid _ (rmulZ_valid _ _ ?_ rS1S5Z_valid)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨by norm_num, REP1Z_valid⟩
  · exact ⟨by norm_num, IMP1Z_valid⟩

private lemma rP1Z_phi : phiZ rP1Z = phi rP1 := by
  have h1 : REltZ.Valid [(0, REP1Z), (16, IMP1Z)] := by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨by norm_num, REP1Z_valid⟩
    · exact ⟨by norm_num, IMP1Z_valid⟩
  have h2 : ∀ p ∈ [(0, REP1), (16, IMP1)], p.1 < 128 := by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num
  rw [rP1Z, rP1, phiZ_reduceREltZ _ (rmulZ_valid _ _ h1 rS1S5Z_valid),
    phiZ_rmulZ _ _ h1 rS1S5Z_valid, phi_rmul _ _ h2 rS1S5_canon, rS1S5Z_phi]
  congr 1
  simp only [phiZ_cons, phiZ_nil, phi_cons, phi_nil, add_zero, evalKeyZ, evalKey,
    REP1Z_eval, IMP1Z_eval]
  norm_num [scov_0]

private lemma rP3Z_valid : REltZ.Valid rP3Z := by
  intro p hp; simp only [rP3Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨by norm_num, REP3Z_valid⟩
  · exact ⟨by norm_num, IMP3Z_valid⟩

private lemma rP3Z_phi : phiZ rP3Z = phi rP3 := by
  simp only [rP3Z, rP3, phiZ_cons, phiZ_nil, phi_cons, phi_nil, add_zero, evalKeyZ, evalKey,
    REP3Z_eval, IMP3Z_eval]
  norm_num [scov_12]

private lemma rX31cZ_valid : REltZ.Valid rX31cZ := by
  intro p hp; simp only [rX31cZ, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨by norm_num, REX31Z_valid⟩
  · exact ⟨by norm_num, kscaleZ_valid _ _ IMX31Z_valid⟩

private lemma rX31cZ_phi : phiZ rX31cZ = phi rX31c := by
  simp only [rX31cZ, rX31c, phiZ_cons, phiZ_nil, phi_cons, phi_nil, add_zero, evalKeyZ, evalKey]
  rw [evalK16Z_kscaleZ, evalK16_kscale, REX31Z_eval, IMX31Z_eval]
  norm_num [scov_6]
  try ring

private lemma rX15Z_valid : REltZ.Valid rX15Z := by
  intro p hp; simp only [rX15Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, X15RAZ_valid⟩
  · exact ⟨by norm_num, X15IAZ_valid⟩
  · exact ⟨by norm_num, X15RBZ_valid⟩
  · exact ⟨by norm_num, X15IBZ_valid⟩

private lemma rX15Z_phi : phiZ rX15Z = phi rX15 := by
  simp only [rX15Z, rX15, phiZ_cons, phiZ_nil, phi_cons, phi_nil, add_zero, evalKeyZ, evalKey,
    X15RAZ_eval, X15IAZ_eval, X15RBZ_eval, X15IBZ_eval]
  norm_num [scov_0]

section BuildTowerZ
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private lemma rSQZ_valid (k : ℕ) : REltZ.Valid (rSQZ k) := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k'
  · intro p hp; simp only [rSQZ, List.mem_singleton] at hp; rw [hp]; exact ⟨by norm_num, oneK16Z_valid⟩
  · intro p hp; simp only [rSQZ, List.mem_singleton] at hp; rw [hp]; exact ⟨by norm_num, oneK16Z_valid⟩
  · intro p hp; simp only [rSQZ, List.mem_singleton] at hp; rw [hp]
    exact ⟨by norm_num, kmulZ_valid _ _ CM2Z_valid IN0VZ_valid⟩
  · intro p hp; simp only [rSQZ, List.mem_singleton] at hp; rw [hp]; exact ⟨by norm_num, oneK16Z_valid⟩
  · intro p hp; simp only [rSQZ, List.mem_singleton] at hp; rw [hp]
    exact ⟨by norm_num, kmulZ_valid _ _ CM4Z_valid IN0VZ_valid⟩
  · exact rS5Z_valid
  · intro p hp; simp only [rSQZ, List.mem_singleton] at hp; rw [hp]
    exact ⟨by norm_num, kmulZ_valid _ _ CM6Z_valid IN0VZ_valid⟩
  · refine rmulZ_valid _ _ (fun p hp => ?_) rS5Z_valid
    simp only [List.mem_singleton] at hp; rw [hp]
    exact ⟨by norm_num, kmulZ_valid CM7Z IN5VZ CM7Z_valid IN5VZ_valid⟩
  · intro p hp; simp only [rSQZ, List.mem_singleton] at hp; rw [hp]
    exact ⟨by norm_num, kmulZ_valid CM8Z IN0VZ CM8Z_valid IN0VZ_valid⟩
  · intro p hp; simp only [rSQZ, List.mem_singleton] at hp; rw [hp]; exact ⟨by norm_num, oneK16Z_valid⟩
  · intro p hp; simp only [rSQZ, List.mem_singleton] at hp; rw [hp]
    exact ⟨by norm_num, kmulZ_valid CM10Z IN0VZ CM10Z_valid IN0VZ_valid⟩
  · intro p hp; simp only [rSQZ, List.mem_singleton] at hp; rw [hp]
    exact ⟨by norm_num, kmulZ_valid CM11Z IN1VZ CM11Z_valid IN1VZ_valid⟩

private lemma rSQZ_phi (k : ℕ) (hk : k < 12) : phiZ (rSQZ k) = phi (rSQ k) := by
  have honeZ : evalK16Z g0C oneK16Z = 1 := by simp [evalK16Z, oneK16Z, evalE8, zeroE8]
  interval_cases k
  · simp only [rSQZ, rSQ, phiZ_cons, phiZ_nil, phi_cons, phi_nil, add_zero, evalKeyZ, evalKey,
      honeZ, evalK16_one16]
    norm_num [scov_1]
  · simp only [rSQZ, rSQ, phiZ_cons, phiZ_nil, phi_cons, phi_nil, add_zero, evalKeyZ, evalKey,
      honeZ, evalK16_one16]
    norm_num [scov_2]
  · simp only [rSQZ, rSQ, phiZ_cons, phiZ_nil, phi_cons, phi_nil, add_zero, evalKeyZ, evalKey]
    rw [evalK16Z_kmulZ CM2Z IN0VZ CM2Z_valid IN0VZ_valid, evalK16_kmul, CM2Z_eval, IN0VZ_eval]
    norm_num [scov_1]
  · simp only [rSQZ, rSQ, phiZ_cons, phiZ_nil, phi_cons, phi_nil, add_zero, evalKeyZ, evalKey,
      honeZ, evalK16_one16]
    norm_num [scov_4]
  · simp only [rSQZ, rSQ, phiZ_cons, phiZ_nil, phi_cons, phi_nil, add_zero, evalKeyZ, evalKey]
    rw [evalK16Z_kmulZ CM4Z IN0VZ CM4Z_valid IN0VZ_valid, evalK16_kmul, CM4Z_eval, IN0VZ_eval]
    norm_num [scov_1]
  · exact rS5Z_phi
  · simp only [rSQZ, rSQ, phiZ_cons, phiZ_nil, phi_cons, phi_nil, add_zero, evalKeyZ, evalKey]
    rw [evalK16Z_kmulZ CM6Z IN0VZ CM6Z_valid IN0VZ_valid, evalK16_kmul, CM6Z_eval, IN0VZ_eval]
    norm_num [scov_1]
  · have h1 : REltZ.Valid [(0, kmulZ CM7Z IN5VZ)] := by
      intro p hp; simp only [List.mem_singleton] at hp; rw [hp]
      exact ⟨by norm_num, kmulZ_valid CM7Z IN5VZ CM7Z_valid IN5VZ_valid⟩
    have h2 : ∀ p ∈ rK (kmul CM7 IN5V), p.1 < 128 := by
      intro p hp; simp only [rK, List.mem_singleton] at hp; rw [hp]; norm_num
    rw [rSQZ, rSQ, phiZ_rmulZ _ _ h1 rS5Z_valid, phi_rmul _ _ h2 rS5_canon, rS5Z_phi]
    congr 1
    simp only [rK, phiZ_cons, phiZ_nil, phi_cons, phi_nil, add_zero, evalKeyZ, evalKey]
    rw [evalK16Z_kmulZ CM7Z IN5VZ CM7Z_valid IN5VZ_valid, evalK16_kmul, CM7Z_eval, IN5VZ_eval]
    norm_num [scov_0]
  · simp only [rSQZ, rSQ, phiZ_cons, phiZ_nil, phi_cons, phi_nil, add_zero, evalKeyZ, evalKey]
    rw [evalK16Z_kmulZ CM8Z IN0VZ CM8Z_valid IN0VZ_valid, evalK16_kmul, CM8Z_eval, IN0VZ_eval]
    norm_num [scov_1]
  · simp only [rSQZ, rSQ, phiZ_cons, phiZ_nil, phi_cons, phi_nil, add_zero, evalKeyZ, evalKey,
      honeZ, evalK16_one16]
    norm_num [scov_8]
  · simp only [rSQZ, rSQ, phiZ_cons, phiZ_nil, phi_cons, phi_nil, add_zero, evalKeyZ, evalKey]
    rw [evalK16Z_kmulZ CM10Z IN0VZ CM10Z_valid IN0VZ_valid, evalK16_kmul, CM10Z_eval, IN0VZ_eval]
    norm_num [scov_1]
  · simp only [rSQZ, rSQ, phiZ_cons, phiZ_nil, phi_cons, phi_nil, add_zero, evalKeyZ, evalKey]
    rw [evalK16Z_kmulZ CM11Z IN1VZ CM11Z_valid IN1VZ_valid, evalK16_kmul, CM11Z_eval, IN1VZ_eval]
    norm_num [scov_2]

private lemma rUPHZ_valid (k : ℕ) : REltZ.Valid (rUPHZ k) := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k'
  · exact roneZ_valid
  · exact rU1Z_valid
  · exact zpowZ_valid 7
  · exact rmulZ_valid _ _ rX31cZ_valid rU1Z_valid
  · exact roneZ_valid
  · exact rmulZ_valid _ _ rX15Z_valid rU1Z_valid
  · exact zpowZ_valid 9
  · exact rmulZ_valid _ _ rP1Z_valid rU1Z_valid
  · exact zpowZ_valid 10
  · exact rmulZ_valid _ _ rP3Z_valid (rmulZ_valid _ _ rX31cZ_valid rU1Z_valid)
  · exact zpowZ_valid 9
  · dsimp only [rUPHZ]
    exact rnegZ_valid _ (rmulZ_valid _ _ rP1Z_valid (rmulZ_valid _ _ rX15Z_valid rU1Z_valid))

lemma zpow_canon {n : ℕ} (_hn : n < 13) : ∀ p ∈ zpow n, p.1 < 128 := zpow_canon_all_nat n

lemma phi_zpow_lt : ∀ n, n < 13 → phi (zpow n) = (phi zeta) ^ n := by
  intro n
  induction n with
  | zero => intro _; simp [zpow, phi_rone]
  | succ k ih =>
    intro hk
    have hk12 : k < 13 := by omega
    rw [zpow, phi_rmul (zpow k) zeta (zpow_canon hk12) zeta_canon, ih hk12, pow_succ]

private lemma zpowZ_phi {n : ℕ} (hn : n < 13) : phiZ (zpowZ n) = phi (zpow n) := by
  rw [zpowZ_pow hn, phi_zpow_lt n hn]

private lemma rUPHZ_phi (k : ℕ) (hk : k < 12) : phiZ (rUPHZ k) = phi (rUPH k) := by
  interval_cases k
  · have h1 : rUPHZ 0 = roneZ := rfl
    have h2 : rUPH 0 = rone := rfl
    rw [h1, h2, roneZ_phi, phi_rone]
  · rw [rUPHZ, rUPH, phiZ_rU1Z, phi_rU1]
  · rw [rUPHZ, rUPH]; exact zpowZ_phi (by norm_num)
  · rw [rUPHZ, rUPH, phiZ_rmulZ _ _ rX31cZ_valid rU1Z_valid,
      phi_rmul _ _ rX31c_canon rU1_canon, rX31cZ_phi, phiZ_rU1Z, phi_rU1]
  · rw [rUPHZ, rUPH, roneZ_phi, phi_rone]
  · rw [rUPHZ, rUPH, phiZ_rmulZ _ _ rX15Z_valid rU1Z_valid,
      phi_rmul _ _ rX15_canon rU1_canon, rX15Z_phi, phiZ_rU1Z, phi_rU1]
  · rw [rUPHZ, rUPH]; exact zpowZ_phi (by norm_num)
  · rw [rUPHZ, rUPH, phiZ_rmulZ _ _ rP1Z_valid rU1Z_valid,
      phi_rmul _ _ rP1_canon rU1_canon, rP1Z_phi, phiZ_rU1Z, phi_rU1]
  · rw [rUPHZ, rUPH]; exact zpowZ_phi (by norm_num)
  · rw [rUPHZ, rUPH, phiZ_rmulZ _ _ rP3Z_valid (rmulZ_valid _ _ rX31cZ_valid rU1Z_valid),
      phiZ_rmulZ _ _ rX31cZ_valid rU1Z_valid,
      phi_rmul _ _ rP3_canon (rmul_canon _ _ rX31c_canon rU1_canon),
      phi_rmul _ _ rX31c_canon rU1_canon, rP3Z_phi, rX31cZ_phi, phiZ_rU1Z, phi_rU1]
  · rw [rUPHZ, rUPH]; exact zpowZ_phi (by norm_num)
  · simp only [rUPHZ, rUPH]
    rw [phiZ_rnegZ, phi_rneg,
      phiZ_rmulZ _ _ rP1Z_valid (rmulZ_valid _ _ rX15Z_valid rU1Z_valid),
      phiZ_rmulZ _ _ rX15Z_valid rU1Z_valid,
      phi_rmul _ _ rP1_canon (rmul_canon _ _ rX15_canon rU1_canon),
      phi_rmul _ _ rX15_canon rU1_canon, rP1Z_phi, rX15Z_phi, phiZ_rU1Z, phi_rU1]

private lemma rZZ_valid (k : ℕ) : REltZ.Valid (rZZ k) :=
  reduceREltZ_valid _ (rmulZ_valid _ _ (rSQZ_valid k) (rUPHZ_valid k))

private lemma rZZ_phi (k : ℕ) (hk : k < 12) : phiZ (rZZ k) = phi (rZ k) := by
  rw [rZZ, rZ, phiZ_reduceREltZ _ (rmulZ_valid _ _ (rSQZ_valid k) (rUPHZ_valid k)),
    phiZ_rmulZ _ _ (rSQZ_valid k) (rUPHZ_valid k), rSQZ_phi k hk, rUPHZ_phi k hk,
    phi_rmul _ _ (rSQ_canon k) (rUPH_canon k)]

private lemma rZBZ_valid (k : ℕ) : REltZ.Valid (rZBZ k) :=
  reduceREltZ_valid _ (rconjZ_valid _ (rZZ_valid k))

private lemma rZBZ_phi (k : ℕ) (hk : k < 12) : phiZ (rZBZ k) = phi (rZB k) := by
  rw [rZBZ, rZB, phiZ_reduceREltZ _ (rconjZ_valid _ (rZZ_valid k)),
    phiZ_rconjZ _ (rZZ_valid k), rZZ_phi k hk, phi_rconj _ (rZ_canon_all k)]

end BuildTowerZ

private def modKZ : ℕ → K16Z
  | 0 => M0Z | 1 => M1Z | 2 => M2Z | 3 => M3Z | 4 => M4Z | 5 => M5Z
  | 6 => M6Z | 7 => M7Z | 8 => M8Z | 9 => M9Z | 10 => M10Z | _ => M11Z

private lemma modKZ_eval (k : ℕ) (hk : k < 12) :
    evalK16Z g0C (modKZ k) = evalK16 g0C (modK k) := by
  interval_cases k
  · exact M0Z_eval
  · exact M1Z_eval
  · exact M2Z_eval
  · exact M3Z_eval
  · exact M4Z_eval
  · exact M5Z_eval
  · exact M6Z_eval
  · exact M7Z_eval
  · exact M8Z_eval
  · exact M9Z_eval
  · exact M10Z_eval
  · exact M11Z_eval

private def eqREltModK (A : REltZ) (v : K16Z) : Bool :=
  match A with
  | [(0, w)] => eqK16Z w v
  | _ => false

private lemma eqREltModK_sound (A : REltZ) (v : K16Z) (h : eqREltModK A v = true) :
    phiZ A = evalK16Z g0C v := by
  cases A with
  | nil => simp [eqREltModK] at h
  | cons p rest =>
    rcases p with ⟨k, w⟩
    cases rest with
    | nil =>
      rcases k with _ | k'
      · simp only [eqREltModK] at h
        simp [phiZ, evalKeyZ, scov, eqK16Z_sound g0C w v h]
      · simp [eqREltModK] at h
    | cons _ _ => simp [eqREltModK] at h

section KernelChecks
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private theorem coord_moduli_Z :
    (List.range 12).all (fun k => eqREltModK (rmulZ (rZBZ k) (rZZ k)) (modKZ k)) = true := by
  decide +kernel

private theorem zeta_pow12_Z : isOneREltZ (zpowZ 12) = true := by decide +kernel

end KernelChecks

theorem norm_sq_eq_one : wh_normSq 12 psi = 1 := by
  have hterm : ∀ k : Fin 12, psi k * star (psi k) = evalK16 g0C (modK k.val) := by
    intro k
    have hconj : star (phi (rZ k.val)) = phi (rZB k.val) := by
      simp only [rZB]
      exact (phi_rconj (rZ k.val) (rZ_canon k.isLt)).symm
    have hm : eqREltModK (rmulZ (rZBZ k.val) (rZZ k.val)) (modKZ k.val) = true := by
      have h := coord_moduli_Z
      rw [List.all_eq_true] at h
      exact h k.val (List.mem_range.mpr k.isLt)
    have hphi : phi (rZB k.val) * phi (rZ k.val) = evalK16 g0C (modK k.val) := by
      rw [← rZBZ_phi k.val k.isLt, ← rZZ_phi k.val k.isLt,
          ← phiZ_rmulZ _ _ (rZBZ_valid k.val) (rZZ_valid k.val),
          eqREltModK_sound _ _ hm, modKZ_eval k.val k.isLt]
    show phi (rZ k.val) * star (phi (rZ k.val)) = _
    rw [hconj, mul_comm, hphi]
  have hsum : (∑ k : Fin 12, psi k * star (psi k))
      = ∑ k : Fin 12, evalK16 g0C (modK k.val) :=
    Finset.sum_congr rfl (fun k _ => hterm k)
  have hnorm_sum :
      kadd M0 (kadd M1 (kadd M2 (kadd M3 (kadd M4 (kadd M5 (kadd M6 (kadd M7
        (kadd M8 (kadd M9 (kadd M10 M11)))))))))) = one16 := by
    simp only [kadd, padd, M0, M1, M2, M3, M4, M5, M6, M7, M8, M9, M10, M11, one16,
      List.cons.injEq, and_true]
    repeat constructor
    all_goals norm_num
  have hone : (∑ k : Fin 12, evalK16 g0C (modK k.val)) = 1 := by
    have h := congrArg (evalK16 g0C) hnorm_sum
    simp only [evalK16_kadd, evalK16_one16] at h
    rw [Fin.sum_univ_eq_sum_range (fun n => evalK16 g0C (modK n)) 12]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, modK]
    linear_combination h
  unfold wh_normSq wh_inner
  rw [hsum, hone]
  simp

theorem Ocab_canon_all :
    ((List.range 12).all fun a => (List.range 12).all fun b =>
      (Ocab a b).all fun p => decide (p.1 < 128)) = true := by
  rw [List.all_eq_true]; intro a _
  rw [List.all_eq_true]; intro b _
  rw [List.all_eq_true]; intro p hp
  apply decide_eq_true
  unfold Ocab at hp
  suffices h : ∀ (L : List ℕ) (acc : RElt), (∀ q ∈ acc, q.1 < 128) →
      ∀ q ∈ L.foldl (fun acc j =>
        radd acc (rmul (rconj (rmul (rZB j) (rZ ((j + 12 - a) % 12))))
          (zpow ((12 - ((j + 12 - a) % 12 * b) % 12) % 12)))) acc, q.1 < 128 from
    h (List.range 12) [] (fun _ h0 => by simp at h0) p hp
  intro L acc hacc
  induction L generalizing acc with
  | nil => simpa using hacc
  | cons j L' ih =>
    simp only [List.foldl_cons]
    refine ih _ (radd_canon _ _ hacc (rmul_canon _ _
      (rconj_canon _ (rmul_canon _ _ (rZB_canon_all j) (rZ_canon_all _)))
      (zpow_canon_all_nat _)))

private structure Vec12 (α : Type) where
  v0 : α
  v1 : α
  v2 : α
  v3 : α
  v4 : α
  v5 : α
  v6 : α
  v7 : α
  v8 : α
  v9 : α
  v10 : α
  v11 : α

private def Vec12.get {α : Type} (v : Vec12 α) : ℕ → α
  | 0 => v.v0
  | 1 => v.v1
  | 2 => v.v2
  | 3 => v.v3
  | 4 => v.v4
  | 5 => v.v5
  | 6 => v.v6
  | 7 => v.v7
  | 8 => v.v8
  | 9 => v.v9
  | 10 => v.v10
  | _ => v.v11

private def mkVec12 {α : Type} (f : ℕ → α) : Vec12 α :=
  ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11⟩

private lemma mkVec12_get {α : Type} (f : ℕ → α) {k : ℕ} (hk : k < 12) :
    (mkVec12 f).get k = f k := by
  interval_cases k <;> rfl

private def zpowZVec : Vec12 REltZ := mkVec12 zpowZ
private def rZZVec   : Vec12 REltZ := mkVec12 rZZ
private def rZBZVec  : Vec12 REltZ := mkVec12 rZBZ

private lemma zpowZVec_get {k : ℕ} (hk : k < 12) : zpowZVec.get k = zpowZ k := mkVec12_get zpowZ hk
private lemma rZZVec_get {k : ℕ} (hk : k < 12) : rZZVec.get k = rZZ k := mkVec12_get rZZ hk
private lemma rZBZVec_get {k : ℕ} (hk : k < 12) : rZBZVec.get k = rZBZ k := mkVec12_get rZBZ hk

private def isEq13Z (v : K16Z) : Bool :=
  v.den != 0 &&
  v.even.c0 * 13 == (v.den : ℤ) &&
  v.even.c1 == 0 && v.even.c2 == 0 && v.even.c3 == 0 &&
  v.even.c4 == 0 && v.even.c5 == 0 && v.even.c6 == 0 && v.even.c7 == 0 &&
  isZeroE8 v.odd

private def isRT13Z (A : REltZ) : Bool :=
  match A with
  | [(0, v)] => isEq13Z v
  | _ => false

private lemma isEq13Z_sound (g : ℂ) (v : K16Z) (h : isEq13Z v = true) :
    evalK16Z g v = (1 / 13 : ℂ) := by
  simp only [isEq13Z, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hden, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, hodd⟩
  have hdnz : (v.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hden
  have h0C : (v.even.c0 : ℂ) * 13 = (v.den : ℂ) := by exact_mod_cast h0
  have hodd0 : evalE8 (g ^ 2) v.odd = 0 := isZeroE8_sound _ _ hodd
  rw [evalK16Z, hodd0]
  simp only [mul_zero, add_zero, evalE8]
  push_cast [h1, h2, h3, h4, h5, h6, h7]
  simp only [mul_zero, add_zero]
  field_simp [hdnz]
  exact h0C

private lemma isRT13Z_sound (A : REltZ) (h : isRT13Z A = true) : phiZ A = (1 / 13 : ℂ) := by
  cases A with
  | nil => simp [isRT13Z] at h
  | cons p rest =>
    rcases p with ⟨k, v⟩
    cases rest with
    | nil =>
      rcases k with _ | k'
      · simp only [isRT13Z] at h
        simp [phiZ, evalKeyZ, scov, isEq13Z_sound g0C v h]
      · simp [isRT13Z] at h
    | cons _ _ => simp [isRT13Z] at h

private def checkStratumZ (a : ℕ) : Bool :=
  let zps := zpowZVec
  let rZZs := rZZVec
  let rZBZs := rZBZVec
  let T := mkVec12 (fun j => reduceREltZ (rmulZ (rZBZs.get j) (rZZs.get ((j + 12 - a) % 12))))
  (List.range 12).all fun b =>
    (a == 0 && b == 0) ||
    (let O := reduceREltZ ((List.range 12).foldl (fun acc j =>
        raddZ acc (rmulZ (T.get j) (zps.get (((j + 12 - a) % 12 * b) % 12)))) ([] : REltZ))
     isRT13Z (rmulZ O (rconjZ O)))

section StratumChecks
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000"""


PART_TAIL = r"""end StratumChecks

private lemma checkStratumZ_all {a : ℕ} (ha : a < 12) : checkStratumZ a = true := by
  interval_cases a
__STRATUM_CASES__

lemma phi_foldl_radd (n : ℕ) (f : ℕ → RElt) (init : RElt) :
    phi ((List.range n).foldl (fun acc j => radd acc (f j)) init)
      = phi init + ∑ j ∈ Finset.range n, phi (f j) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      phi_radd, ih, Finset.sum_range_succ]
    ring

private lemma phiZ_foldl_raddZ (n : ℕ) (f : ℕ → REltZ) (hf : ∀ j < n, REltZ.Valid (f j))
    (init : REltZ) (hinit : REltZ.Valid init) :
    REltZ.Valid ((List.range n).foldl (fun acc j => raddZ acc (f j)) init) ∧
    phiZ ((List.range n).foldl (fun acc j => raddZ acc (f j)) init)
      = phiZ init + ∑ j ∈ Finset.range n, phiZ (f j) := by
  induction n with
  | zero => simp [hinit]
  | succ m ih =>
    have hm := ih (fun j hj => hf j (Nat.lt_succ_of_lt hj))
    have hfm : REltZ.Valid (f m) := hf m (Nat.lt_succ_self m)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Finset.sum_range_succ]
    refine ⟨raddZ_valid _ _ hm.1 hfm, ?_⟩
    rw [phiZ_raddZ _ _ hm.1 hfm, hm.2]
    ring

lemma overlap_normSq {a b : ℕ} (ha : a < 12) (hb : b < 12) (h : ¬(a = 0 ∧ b = 0)) :
    Complex.normSq (phi (Oab a b)) = 1 / 13 := by
  have hchk := checkStratumZ_all ha
  dsimp only [checkStratumZ] at hchk
  rw [List.all_eq_true] at hchk
  have hbchk := hchk b (List.mem_range.mpr hb)
  rw [Bool.or_eq_true] at hbchk
  rcases hbchk with hz | hrt
  · rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hz
    exact absurd ⟨hz.1, hz.2⟩ h
  · set T := mkVec12 (fun j => reduceREltZ (rmulZ (rZBZVec.get j) (rZZVec.get ((j + 12 - a) % 12))))
    let fZ : ℕ → REltZ := fun j =>
      rmulZ (T.get j) (zpowZVec.get (((j + 12 - a) % 12 * b) % 12))
    have hT_valid : ∀ j < 12, REltZ.Valid (T.get j) := by
      intro j hj
      have hj' : (j + 12 - a) % 12 < 12 := Nat.mod_lt _ (by norm_num)
      change REltZ.Valid ((mkVec12 (fun j =>
        reduceREltZ (rmulZ (rZBZVec.get j) (rZZVec.get ((j + 12 - a) % 12))))).get j)
      rw [mkVec12_get _ hj, rZBZVec_get hj, rZZVec_get hj']
      exact reduceREltZ_valid _ (rmulZ_valid _ _ (rZBZ_valid j) (rZZ_valid _))
    have hfZ_valid : ∀ j < 12, REltZ.Valid (fZ j) := by
      intro j hj
      dsimp only [fZ]
      have he : ((j + 12 - a) % 12 * b) % 12 < 12 := Nat.mod_lt _ (by norm_num)
      rw [zpowZVec_get he]
      exact rmulZ_valid _ _ (hT_valid j hj) (zpowZ_valid _)
    have hfold := phiZ_foldl_raddZ 12 fZ hfZ_valid [] (fun _ h0 => by simp at h0)
    set Oraw := (List.range 12).foldl (fun acc j => raddZ acc (fZ j)) ([] : REltZ)
    have hO_valid : REltZ.Valid (reduceREltZ Oraw) := reduceREltZ_valid Oraw hfold.1
    have hprod : phiZ (reduceREltZ Oraw) * star (phiZ (reduceREltZ Oraw)) = (1 / 13 : ℂ) := by
      have h1 := isRT13Z_sound _ hrt
      rwa [phiZ_rmulZ _ _ hO_valid (rconjZ_valid _ hO_valid),
           phiZ_rconjZ _ hO_valid] at h1
    have hphiO : phiZ (reduceREltZ Oraw) = phi (Oab a b) := by
      rw [phiZ_reduceREltZ Oraw hfold.1, hfold.2, phiZ_nil, zero_add]
      unfold Oab
      rw [phi_foldl_radd, phi_nil, zero_add]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj12 : j < 12 := Finset.mem_range.mp hj
      have hj' : (j + 12 - a) % 12 < 12 := Nat.mod_lt _ (by norm_num)
      have he : ((j + 12 - a) % 12 * b) % 12 < 12 := Nat.mod_lt _ (by norm_num)
      dsimp only [fZ]
      rw [phiZ_rmulZ _ _ (hT_valid j hj12) (by rw [zpowZVec_get he]; exact zpowZ_valid _)]
      have hTj : phiZ (T.get j) = phi (rmul (rZB j) (rZ ((j + 12 - a) % 12))) := by
        change phiZ ((mkVec12 (fun j =>
          reduceREltZ (rmulZ (rZBZVec.get j) (rZZVec.get ((j + 12 - a) % 12))))).get j) = _
        rw [mkVec12_get _ hj12, rZBZVec_get hj12, rZZVec_get hj',
            phiZ_reduceREltZ _ (rmulZ_valid _ _ (rZBZ_valid j) (rZZ_valid _)),
            phiZ_rmulZ _ _ (rZBZ_valid j) (rZZ_valid _),
            rZBZ_phi j hj12, rZZ_phi _ hj',
            phi_rmul _ _ (rZB_canon_all j) (rZ_canon_all _)]
      have hze : phiZ (zpowZVec.get (((j + 12 - a) % 12 * b) % 12))
          = phi (zpow (((j + 12 - a) % 12 * b) % 12)) := by
        rw [zpowZVec_get he, zpowZ_phi (by omega)]
      rw [hTj, hze, phi_rmul _ _
        (rmul_canon _ _ (rZB_canon_all j) (rZ_canon_all _)) (zpow_canon_all_nat _)]
    rw [hphiO] at hprod
    have hmc := Complex.mul_conj (phi (Oab a b))
    rw [show (starRingEnd ℂ) (phi (Oab a b)) = star (phi (Oab a b)) from rfl] at hmc
    rw [hmc] at hprod
    apply Complex.ofReal_inj.mp
    rw [hprod]; norm_num

lemma phi_zeta_im : (phi zeta).im = 1 / 2 := by
  have k0 : evalKey 0 (kscale (1/2) (kmul W3 OA5))
      = evalK16 g0C (kscale (1/2) (kmul W3 OA5)) := by simp [evalKey]
  have k16 : evalKey 16 (kscale (1/2) one16)
      = evalK16 g0C (kscale (1/2) one16) * iVal := by simp [evalKey, iVal]
  have k32 : evalKey 32 W3 = evalK16 g0C W3 * c5Val := by simp [evalKey]
  have hzeta : phi zeta = evalK16 g0C (kscale (1/2) (kmul W3 OA5))
      + evalK16 g0C (kscale (1/2) one16) * iVal + evalK16 g0C W3 * c5Val := by
    simp only [phi, zeta, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [k0, k16, k32]; ring
  have hmid : evalK16 g0C (kscale (1/2) one16) = ((1/2 : ℝ) : ℂ) := by
    simp [kscale, one16, evalK16]
  rw [hzeta, hmid, ← evalR_ofReal (kscale (1/2) (kmul W3 OA5)), ← evalR_ofReal W3,
    show c5Val = (((-oaR + Real.sqrt (oaR ^ 2 - 4 * obR)) / 2 : ℝ) : ℂ) from rfl]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    iVal, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, add_zero, zero_add]

lemma phi_zeta_pin : phi zeta = omega_d 12 ∨ phi zeta = omega_d 12 ^ 5 := by
  have h12 : (phi zeta) ^ 12 = 1 := by
    have hz := phi_zpow_lt 12 (by norm_num)
    have h1 : phiZ (zpowZ 12) = 1 := isOneREltZ_sound _ zeta_pow12_Z
    rw [zpowZ_phi (by norm_num)] at h1
    rw [h1] at hz
    exact hz.symm
  have hns : Complex.normSq (phi zeta) = 1 := by
    have hx12 : Complex.normSq (phi zeta) ^ 12 = 1 := by rw [← map_pow, h12, map_one]
    exact (pow_eq_one_iff_of_nonneg (Complex.normSq_nonneg _) (by norm_num)).mp hx12
  have hre2 : (phi zeta).re ^ 2 = 3 / 4 := by
    have hna : (phi zeta).re * (phi zeta).re + (phi zeta).im * (phi zeta).im = 1 := by
      rw [← Complex.normSq_apply]; exact hns
    rw [phi_zeta_im] at hna; nlinarith [hna]
  have hsq3 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]; norm_num
  have hcases : (phi zeta).re = Real.sqrt 3 / 2 ∨ (phi zeta).re = -(Real.sqrt 3) / 2 := by
    have hfac : ((phi zeta).re - Real.sqrt 3 / 2) * ((phi zeta).re + Real.sqrt 3 / 2) = 0 := by
      nlinarith [hre2, hsq3]
    rcases mul_eq_zero.mp hfac with h1 | h1
    · left; linarith
    · right; linarith
  have hom : omega_d 12 = ((Real.sqrt 3 / 2 : ℝ) : ℂ) + ((1/2 : ℝ) : ℂ) * Complex.I := by
    have h1 : omega_d 12 = Complex.exp (((Real.pi / 6 : ℝ) : ℂ) * Complex.I) := by
      rw [omega_d]; congr 1; push_cast; ring
    rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_six, Real.sin_pi_div_six]
  have hom5 : omega_d 12 ^ 5 = ((-(Real.sqrt 3) / 2 : ℝ) : ℂ) + ((1/2 : ℝ) : ℂ) * Complex.I := by
    have h1 : omega_d 12 ^ 5 = Complex.exp (((5 * Real.pi / 6 : ℝ) : ℂ) * Complex.I) := by
      rw [omega_d, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show (5 * Real.pi / 6 : ℝ) = Real.pi - Real.pi / 6 by ring,
      Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_six, Real.sin_pi_div_six]
    push_cast; ring
  have hom_re : (omega_d 12).re = Real.sqrt 3 / 2 := by
    rw [hom]; simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
  have hom_im : (omega_d 12).im = 1 / 2 := by
    rw [hom]; simp [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
  have hom5_re : (omega_d 12 ^ 5).re = -(Real.sqrt 3) / 2 := by
    rw [hom5]; simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
  have hom5_im : (omega_d 12 ^ 5).im = 1 / 2 := by
    rw [hom5]; simp [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
  rcases hcases with hre | hre
  · left; apply Complex.ext
    · rw [hre, hom_re]
    · rw [phi_zeta_im, hom_im]
  · right; apply Complex.ext
    · rw [hre, hom5_re]
    · rw [phi_zeta_im, hom5_im]

lemma Z_iterate (b : ℕ) (v : Fin 12 → ℂ) (k : Fin 12) :
    (Z_d 12)^[b] v k = omega_d 12 ^ (b * k.val) * v k := by
  induction b with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ', Function.comp_apply]
    simp only [Z_d]
    rw [ih, ← mul_assoc, ← pow_add, show k.val + n * k.val = (n + 1) * k.val from by ring]

lemma X_iterate (a : ℕ) (v : Fin 12 → ℂ) (k : Fin 12) :
    (X_d 12)^[a] v k = v ⟨(k.val + a * 11) % 12, Nat.mod_lt _ (by norm_num)⟩ := by
  induction a generalizing k with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    congr 1
    apply Fin.ext
    have := k.isLt; simp only; omega
  | succ n ih =>
    rw [Function.iterate_succ', Function.comp_apply]
    simp only [X_d]
    rw [ih]
    congr 1
    apply Fin.ext
    simp only
    omega

lemma omega12_pow12 : omega_d 12 ^ 12 = 1 := by
  have h : omega_d 12 ^ 12 = Complex.exp (2 * Real.pi * Complex.I) := by
    rw [omega_d, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

lemma cpow_mod12 (z : ℂ) (hz : z ^ 12 = 1) (e : ℕ) : z ^ (e % 12) = z ^ e := by
  conv_rhs => rw [← Nat.div_add_mod e 12]
  rw [pow_add, pow_mul, hz, one_pow, one_mul]

lemma D_ah_closed (a b : Fin 12) (k : Fin 12) :
    D_ah 12 a b 0 psi k
      = omega_d 12 ^ (b.val * ((k.val + a.val * 11) % 12))
        * psi ⟨(k.val + a.val * 11) % 12, Nat.mod_lt _ (by norm_num)⟩ := by
  simp only [D_ah, Fin.val_zero, pow_zero, one_mul]
  rw [X_iterate, Z_iterate]

lemma cw_congr {A B : ℕ} (h : A ≡ B [MOD 12]) :
    star (omega_d 12) ^ A = star (omega_d 12) ^ B := by
  have hz : star (omega_d 12) ^ 12 = 1 := by rw [← star_pow, omega12_pow12, star_one]
  rw [← cpow_mod12 _ hz A, ← cpow_mod12 _ hz B, show A % 12 = B % 12 from h]

lemma T_canon {j j' : ℕ} (_hj : j < 12) (_hj' : j' < 12) :
    ∀ p ∈ rmul (rZB j) (rZ j'), p.1 < 128 :=
  rmul_canon _ _ (rZB_canon_all j) (rZ_canon_all j')

lemma phi_OabTerm (a b' j : ℕ) (hj : j < 12) :
    phi (rmul (rmul (rZB j) (rZ ((j + 12 - a) % 12)))
      (zpow (((j + 12 - a) % 12 * b') % 12)))
      = star (psi ⟨j, hj⟩) * psi ⟨(j + 12 - a) % 12, Nat.mod_lt _ (by norm_num)⟩
        * (phi zeta) ^ (((j + 12 - a) % 12 * b') % 12) := by
  have hidx : (j + 12 - a) % 12 < 12 := Nat.mod_lt _ (by norm_num)
  have he : ((j + 12 - a) % 12 * b') % 12 < 13 := by omega
  have hrzb : phi (rZB j) = star (psi ⟨j, hj⟩) := by
    rw [rZB, phi_rconj (rZ j) (rZ_canon hj)]
    exact rfl
  rw [phi_rmul _ _ (T_canon hj hidx) (zpow_canon he), phi_zpow_lt _ he,
    phi_rmul _ _ (rZB_canon hj) (rZ_canon hidx), hrzb]
  exact rfl

lemma equiangular_bridge (a b : Fin 12) (h : (a, b) ≠ (0, 0)) :
    ∃ b' : ℕ, b' < 12 ∧ ¬(a.val = 0 ∧ b' = 0) ∧
      wh_inner 12 psi (D_ah 12 a b 0 psi) = star (phi (Oab a.val b')) := by
  obtain ⟨m, hm, hZ⟩ : ∃ m, (m = 1 ∨ m = 5) ∧ phi zeta = omega_d 12 ^ m := by
    rcases phi_zeta_pin with hp | hp
    · exact ⟨1, Or.inl rfl, by rw [hp, pow_one]⟩
    · exact ⟨5, Or.inr rfl, hp⟩
  refine ⟨(m * b.val) % 12, Nat.mod_lt _ (by norm_num), ?_, ?_⟩
  · rintro ⟨ha0, hb0⟩
    apply h
    have hb : b.val = 0 := by rcases hm with rfl | rfl <;> (have := b.isLt; omega)
    exact Prod.ext (Fin.ext ha0) (Fin.ext hb)
  · have hbcong : b.val ≡ m * ((m * b.val) % 12) [MOD 12] := by
      have h1 : m * ((m * b.val) % 12) ≡ m * (m * b.val) [MOD 12] :=
        (Nat.mod_modEq (m * b.val) 12).mul_left m
      have h2 : m * (m * b.val) ≡ b.val [MOD 12] := by
        rcases hm with rfl | rfl
        · simp [Nat.ModEq]
        · calc 5 * (5 * b.val) = 25 * b.val := by ring
            _ ≡ 1 * b.val [MOD 12] := (by decide : (25 : ℕ) ≡ 1 [MOD 12]).mul_right b.val
            _ = b.val := one_mul _
      exact (h1.trans h2).symm
    rw [wh_inner, Oab, phi_foldl_radd, phi_nil, zero_add, star_sum,
      ← Fin.sum_univ_eq_sum_range _ 12]
    apply Finset.sum_congr rfl
    intro k _
    have hjk : (k.val + a.val * 11) % 12 = (k.val + 12 - a.val) % 12 := by
      have := a.isLt; have := k.isLt; omega
    have hpsi : psi ⟨(k.val + a.val * 11) % 12, Nat.mod_lt _ (by norm_num)⟩
        = psi ⟨(k.val + 12 - a.val) % 12, Nat.mod_lt _ (by norm_num)⟩ :=
      congrArg psi (Fin.ext hjk)
    rw [D_ah_closed, hpsi, hjk, phi_OabTerm a.val ((m * b.val) % 12) k.val k.isLt]
    have hphase : star (omega_d 12) ^ (b.val * ((k.val + 12 - a.val) % 12))
        = star (omega_d 12) ^ (m * (((k.val + 12 - a.val) % 12 * ((m * b.val) % 12)) % 12)) := by
      apply cw_congr
      calc b.val * ((k.val + 12 - a.val) % 12)
          ≡ m * ((m * b.val) % 12) * ((k.val + 12 - a.val) % 12) [MOD 12] := hbcong.mul_right _
        _ = m * (((k.val + 12 - a.val) % 12) * ((m * b.val) % 12)) := by ring
        _ ≡ m * ((((k.val + 12 - a.val) % 12) * ((m * b.val) % 12)) % 12) [MOD 12] :=
            (Nat.mod_modEq _ _).symm.mul_left m
    rw [hZ]
    simp only [star_mul', star_pow, star_star, ← pow_mul]
    rw [hphase]
    ring

theorem equiangular : ∀ (a b : Fin 12), (a, b) ≠ (0, 0) →
    ((12 : ℝ) + 1) * ‖wh_inner 12 psi (D_ah 12 a b 0 psi)‖ ^ 2 = 1 := by
  intro a b h
  obtain ⟨b', hb', hne, hbr⟩ := equiangular_bridge a b h
  rw [hbr, norm_star, Complex.sq_norm, overlap_normSq a.isLt hb' hne]
  norm_num

theorem d12_sic_exists : IsSICPOVM 12 psi :=
  { norm_eq := norm_sq_eq_one
    equiangular := equiangular }

theorem crystal_forces_d12_sic : SICPOVM_Exists 12 := by
  refine ⟨psi, d12_sic_exists⟩

end
end SIC.D12.Embedding
#print SIC.D12.Embedding.d12_sic_exists"""


def main() -> int:
    if not EMB.exists():
        print(f"Missing {EMB}; run from ~/imsgct/p4rakernel/p4ramill", file=sys.stderr)
        return 1

    if not BAK.exists():
        shutil.copy2(EMB, BAK)
        print(f"Saved backup -> {BAK}")
    orig_src = BAK.read_text()

    print("=== [1/4] Extract boundary certificates & exact ring pairs ===")
    cert_defs = extract_cert_defs(orig_src)
    ring_pairs = extract_ring_pairs()
    qd5vp, pmd5vp = make_qd5v_pairs(cert_defs)

    print("=== [2/4] Write native_decide-free SIC_D12_Embedding.lean ===")
    new_src = build_lean_source(cert_defs, ring_pairs, qd5vp, pmd5vp)
    assert "native_decide" not in new_src
    EMB.write_text(new_src)

    print("=== [3/4] Build Imscribing.Millennium.SICToOpenQuantum23 ===")
    try:
        run(["lake", "build", "Imscribing.Millennium.SICToOpenQuantum23"])
    except Exception as exc:
        print(f"Build failed ({exc}); restoring {BAK} -> {EMB}", file=sys.stderr)
        shutil.copy2(BAK, EMB)
        return 2

    print("=== [4/4] Verify zero extra axioms ===")
    ax = run(
        ["lake", "env", "lean", "--stdin"],
        stdin_text=(
            "import Imscribing.Millennium.SICToOpenQuantum23\n"
            "#print axioms SIC.D12.Embedding.d12_sic_exists\n"
            "#print axioms SIC.D12.Embedding.crystal_forces_d12_sic\n"
            "#print axioms Imscribing.Millennium.SICToOpenQuantum23.sicPOVM_Exists_to_OpenQuantum23\n"
            "#print axioms Imscribing.Millennium.SICToOpenQuantum23.d12_open_quantum_23\n"
        ),
        capture=True,
    )
    parsed = parse_axioms(ax.stdout)
    syms = [
        "SIC.D12.Embedding.d12_sic_exists",
        "SIC.D12.Embedding.crystal_forces_d12_sic",
        "Imscribing.Millennium.SICToOpenQuantum23.sicPOVM_Exists_to_OpenQuantum23",
        "Imscribing.Millennium.SICToOpenQuantum23.d12_open_quantum_23",
    ]
    bad = False
    for s in syms:
        axs = parsed.get(s)
        if axs is None or (axs - ALLOWED_AXIOMS):
            print(f"FAIL: {s} -> {axs}", file=sys.stderr)
            bad = True
        else:
            print(f"PASS: {s} -> {sorted(axs)}")
    return 3 if bad else 0


if __name__ == "__main__":
    raise SystemExit(main())
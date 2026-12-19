#!/usr/bin/env python3
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path.cwd()
TARGET = ROOT / "Imscribing" / "Millennium" / "SICToOpenQuantum23.lean"
EMBEDDING = ROOT / "Imscribing" / "Millennium" / "SIC_D12_Embedding.lean"
STARK = ROOT / "Imscribing" / "Millennium" / "SIC_POVM_Stark.lean"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def run(cmd: list[str], stdin_text: str | None = None, check: bool = True) -> subprocess.CompletedProcess[str]:
    print(f"+ {' '.join(cmd)}", flush=True)
    proc = subprocess.run(
        cmd,
        cwd=ROOT,
        input=stdin_text,
        text=True,
        capture_output=stdin_text is not None,
    )
    if stdin_text is not None:
        if proc.stdout:
            print(proc.stdout, end="")
        if proc.stderr:
            print(proc.stderr, end="", file=sys.stderr)
    if check and proc.returncode != 0:
        raise RuntimeError(f"Command failed ({proc.returncode}): {' '.join(cmd)}")
    return proc


def parse_axioms(output: str) -> dict[str, set[str]]:
    res: dict[str, set[str]] = {}
    pat = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]", re.S)
    for m in pat.finditer(output):
        name = m.group(1).strip()
        axs = {a.strip() for a in m.group(2).split(",") if a.strip()}
        res[name] = axs
    return res


SICS_BRIDGE_BLOCK = """\
section SICsBridge

open scoped ComplexOrder MatrixGroups

private lemma rankOneHProjector_vec {d : ℕ} [NeZero d] {P : Mat(d, ℂ)}
    (hherm : P.conjTranspose = P) (hidem : P * P = P) (htrace : P.trace = 1) :
    ∃ v : EuclideanSpace ℂ (Fin d), ‖v‖ = 1 ∧
      ∀ i j : Fin d, P i j = v i * star (v j) := by
  have hex_j₀ : ∃ j₀ : Fin d, P j₀ j₀ ≠ 0 := by
    by_contra hall
    push_neg at hall
    have hsum0 : (∑ j : Fin d, P j j) = 0 := Finset.sum_eq_zero fun j _ => hall j
    have htr0 : P.trace = 0 := hsum0
    rw [htrace] at htr0
    exact one_ne_zero htr0
  obtain ⟨j₀, hj₀⟩ := hex_j₀
  let c : Fin d → ℂ := fun i => P i j₀
  have hnorm_sum : ((∑ i : Fin d, Complex.normSq (c i) : ℝ) : ℂ) = P j₀ j₀ := by
    push_cast
    calc
      ∑ i : Fin d, (Complex.normSq (c i) : ℂ)
          = ∑ i : Fin d, c i * star (c i) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [show star (c i) = starRingEnd ℂ (c i) from rfl, Complex.mul_conj]
      _ = ∑ i : Fin d, P j₀ i * P i j₀ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hji : P j₀ i = star (P i j₀) := by
              calc
                P j₀ i = P.conjTranspose j₀ i := by rw [hherm]
                _ = star (P i j₀) := by simp [Matrix.conjTranspose_apply]
            rw [hji, mul_comm]
      _ = (P * P) j₀ j₀ := (Matrix.mul_apply P P j₀ j₀).symm
      _ = P j₀ j₀ := by rw [hidem]
  let n2 : ℝ := ∑ i : Fin d, Complex.normSq (c i)
  have hn2_nonneg : 0 ≤ n2 := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (c i)
  have hn2_ne : n2 ≠ 0 := by
    intro h0
    apply hj₀
    rw [← hnorm_sum, h0, Complex.ofReal_zero]
  let α : ℝ := (Real.sqrt n2)⁻¹
  have hα2 : α ^ 2 * n2 = 1 := by
    dsimp [α]
    rw [inv_pow, Real.sq_sqrt hn2_nonneg, inv_mul_cancel₀ hn2_ne]
  let v : EuclideanSpace ℂ (Fin d) :=
    (WithLp.equiv 2 (Fin d → ℂ)).symm (fun i => (α : ℂ) * c i)
  have hv_sum : ∑ i : Fin d, v i * star (v i) = 1 := by
    have hterm : ∀ i : Fin d, v i * star (v i) = ((α ^ 2 : ℝ) : ℂ) * (c i * star (c i)) := by
      intro i
      change ((α : ℂ) * c i) * star ((α : ℂ) * c i) = _
      rw [star_mul', show star (α : ℂ) = (α : ℂ) from Complex.conj_ofReal α]
      push_cast
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hcc : ∑ i : Fin d, c i * star (c i) = (n2 : ℂ) := by
      rw [← hnorm_sum]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show star (c i) = starRingEnd ℂ (c i) from rfl, Complex.mul_conj]
    rw [hcc]
    exact_mod_cast hα2
  have hv_sq : ‖v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    apply Complex.ofReal_inj.mp
    rw [Complex.ofReal_one, ← hv_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    rfl
  have hv_norm : ‖v‖ = 1 := by nlinarith [norm_nonneg v]
  let Q : Mat(d, ℂ) := fun i j => v i * star (v j)
  have hQh : Q.conjTranspose = Q := by
    ext i j
    simp [Q, Matrix.conjTranspose_apply, mul_comm]
  have hQtr : Q.trace = 1 := by
    change ∑ i : Fin d, v i * star (v i) = 1
    exact hv_sum
  have hQQ : Q * Q = Q := by
    ext i j
    rw [Matrix.mul_apply]
    have hterm : ∀ k : Fin d, Q i k * Q k j = (v i * star (v j)) * (v k * star (v k)) := by
      intro k
      dsimp [Q]
      ring
    simp_rw [hterm, ← Finset.mul_sum, hv_sum, mul_one]
    rfl
  have hPQ : P * Q = Q := by
    ext i j
    rw [Matrix.mul_apply]
    have hterm : ∀ k : Fin d, P i k * Q k j = ((α : ℂ) * star (v j)) * (P i k * P k j₀) := by
      intro k
      dsimp [Q]
      have hvk : v k = (α : ℂ) * P k j₀ := rfl
      rw [hvk]
      ring
    simp_rw [hterm, ← Finset.mul_sum, ← Matrix.mul_apply, hidem]
    change (α : ℂ) * star (v j) * P i j₀ = v i * star (v j)
    have hvi : v i = (α : ℂ) * P i j₀ := rfl
    rw [hvi]
    ring
  have hQP : Q * P = Q := by
    calc
      Q * P = Q.conjTranspose * P.conjTranspose := by rw [hQh, hherm]
      _ = (P * Q).conjTranspose := (Matrix.conjTranspose_mul P Q).symm
      _ = Q.conjTranspose := by rw [hPQ]
      _ = Q := hQh
  have hdiff : P - Q = 0 := by
    apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    have hch : (P - Q).conjTranspose = P - Q := by
      simp [hherm, hQh]
    rw [hch]
    rw [show (P - Q) * (P - Q) = P * P - P * Q - Q * P + Q * Q by noncomm_ring]
    simp only [Matrix.trace_add, Matrix.trace_sub, hidem, hPQ, hQP, hQQ, htrace, hQtr]
    ring
  exact ⟨v, hv_norm, fun i j => by rw [sub_eq_zero.mp hdiff]; rfl⟩

/-- Any rank-1 `SIC.IsRSIC` projector family gives an `OpenQuantumProblem23` SIC-POVM frame. -/
theorem isRSIC_one_to_OpenQuantum23 (d : ℕ) [NeZero d]
    (P : Fin d × Fin d → Mat(d, ℂ)) (hrsic : SIC.IsRSIC 1 P) :
    HasOpenQuantum23SIC d := by
  have hex : ∀ p : Fin d × Fin d,
      ∃ v : EuclideanSpace ℂ (Fin d), ‖v‖ = 1 ∧
        ∀ i j : Fin d, P p i j = v i * star (v j) := fun p =>
    rankOneHProjector_vec
      (hrsic.isRankRHProjector p).isHProjector.hermitian.eq
      (by simpa [pow_two] using (hrsic.isRankRHProjector p).isHProjector.idempotent)
      (by simpa using (hrsic.isRankRHProjector p).trace_eq)
  choose vec hvec_norm hvec_eq using hex
  let idxEquiv : Fin (d ^ 2) ≃ Fin d × Fin d :=
    (Equiv.cast (congrArg Fin (sq d))).trans finProdFinEquiv.symm
  refine ⟨fun i => vec (idxEquiv i), fun i => hvec_norm (idxEquiv i), ?_⟩
  by_cases hd : 1 < d
  · intro i j hij
    have hpq : idxEquiv i ≠ idxEquiv j := idxEquiv.injective.ne hij
    have htf := SIC.rsic_trace_formula 1 hd P hrsic (idxEquiv i) (idxEquiv j)
    rw [if_neg hpq] at htf
    have htr_overlap :
        (P (idxEquiv i) * P (idxEquiv j)).trace =
          (Complex.normSq (∑ k : Fin d, star (vec (idxEquiv i) k) * vec (idxEquiv j) k) : ℂ) := by
      change ∑ r : Fin d, (P (idxEquiv i) * P (idxEquiv j)) r r = _
      simp_rw [Matrix.mul_apply, hvec_eq]
      calc
        ∑ r : Fin d, ∑ k : Fin d,
            (vec (idxEquiv i) r * star (vec (idxEquiv i) k)) *
              (vec (idxEquiv j) k * star (vec (idxEquiv j) r))
            = ∑ r : Fin d, (vec (idxEquiv i) r * star (vec (idxEquiv j) r)) *
                ∑ k : Fin d, star (vec (idxEquiv i) k) * vec (idxEquiv j) k := by
                refine Finset.sum_congr rfl fun r _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ => ?_
                ring
        _ = (∑ r : Fin d, vec (idxEquiv i) r * star (vec (idxEquiv j) r)) *
              ∑ k : Fin d, star (vec (idxEquiv i) k) * vec (idxEquiv j) k := by
              rw [← Finset.sum_mul]
        _ = star (∑ k : Fin d, star (vec (idxEquiv i) k) * vec (idxEquiv j) k) *
              ∑ k : Fin d, star (vec (idxEquiv i) k) * vec (idxEquiv j) k := by
              congr 1
              rw [star_sum]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [star_mul', star_star]
        _ = (Complex.normSq (∑ k : Fin d, star (vec (idxEquiv i) k) * vec (idxEquiv j) k) : ℂ) := by
              rw [mul_comm, show star (∑ k : Fin d, star (vec (idxEquiv i) k) * vec (idxEquiv j) k) =
                starRingEnd ℂ (∑ k : Fin d, star (vec (idxEquiv i) k) * vec (idxEquiv j) k) from rfl,
                Complex.mul_conj]
    rw [htr_overlap] at htf
    have hre := Complex.ofReal_inj.mp htf
    have hd1 : (d : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) < d := by exact_mod_cast hd
      linarith
    have hd2 : (d : ℝ) + 1 ≠ 0 := by positivity
    rw [hre]
    field_simp [hd1, hd2]
    ring
  · have hd1 : d = 1 := by
      have hp := NeZero.pos d
      omega
    subst d
    intro i j hij
    have hij_eq : i = j := by ext; omega
    exact absurd hij_eq hij

/-- Unconditional `OpenQuantumProblem23` SIC-POVM existence in every dimension `d ≥ 1`. -/
theorem all_open_quantum_23 (d : ℕ) (hd : 1 ≤ d) : HasOpenQuantum23SIC d := by
  letI : NeZero d := ⟨by omega⟩
  have hfid := SIC.exists_rankOneFiducial d hd
  dsimp only at hfid
  rcases hfid with ⟨P₀, hP₀⟩
  convert isRSIC_one_to_OpenQuantum23 d (SIC.WHCovariantFamily P₀) hP₀.isRSIC

end SICsBridge

/-- Direct `OpenQuantumProblem23` SIC-POVM existence in `d = 12`,
    discharged without `native_decide` / Stark axioms via `all_open_quantum_23`. -/
theorem d12_open_quantum_23 : HasOpenQuantum23SIC 12 :=
  all_open_quantum_23 12 (by decide)

#print axioms sicPOVM_Exists_to_OpenQuantum23
#print axioms isRSIC_one_to_OpenQuantum23
#print axioms all_open_quantum_23
#print axioms d12_open_quantum_23
"""


def patch_sic_to_oq23() -> None:
    src = TARGET.read_text()
    bak = TARGET.with_suffix(".lean.bak")
    shutil.copy2(TARGET, bak)
    print(f"Backed up {TARGET} -> {bak}")

    old_imp = "import Imscribing.Millennium.SIC_D12_Embedding"
    new_imps = (
        "import SICs.Quantum.RSIC\n"
        "import SICs.Quantum.Fiducials\n"
        "import SICs.Principal.Construction.Existence"
    )
    if old_imp in src:
        src = src.replace(old_imp, new_imps, 1)
    elif "import SICs.Principal.Construction.Existence" not in src:
        src = src.replace(
            "import Imscribing.Millennium.SIC_POVM_Stark",
            "import Imscribing.Millennium.SIC_POVM_Stark\n" + new_imps,
            1,
        )

    marker = "/-- Direct `OpenQuantumProblem23` SIC-POVM existence in `d = 12`,"
    if marker in src:
        head = src.split(marker, 1)[0]
    else:
        tail_anchor = "theorem d12_open_quantum_23"
        if tail_anchor not in src:
            raise RuntimeError(f"Could not find tail anchor in {TARGET}")
        head = src.split(tail_anchor, 1)[0]

    new_src = head.rstrip() + "\n\n" + SICS_BRIDGE_BLOCK + "\nend\nend Imscribing.Millennium.SICToOpenQuantum23\n"
    TARGET.write_text(new_src)
    print(f"Patched {TARGET}")


def main() -> int:
    if not (ROOT / "lakefile.toml").exists() or not TARGET.exists():
        print("Run this script from ~/imsgct/p4rakernel/p4ramill", file=sys.stderr)
        return 1

    print("\n=== [1/4] Build SICs.Principal.Construction.Existence ===")
    run(["lake", "build", "SICs.Principal.Construction.Existence"])

    print("\n=== [2/4] Audit SIC.exists_rankOneFiducial axioms ===")
    ax_sics = run(
        ["lake", "env", "lean", "--stdin"],
        stdin_text="import SICs.Principal.Construction.Existence\n#print axioms SIC.exists_rankOneFiducial\n",
    )
    parsed_sics = parse_axioms(ax_sics.stdout)
    sics_axs = parsed_sics.get("SIC.exists_rankOneFiducial", set())
    extra_sics = sics_axs - ALLOWED_AXIOMS
    if not sics_axs or extra_sics:
        print(f"ERROR: SIC.exists_rankOneFiducial has unexpected axioms: {sorted(sics_axs)}", file=sys.stderr)
        return 2
    print(f"OK: SIC.exists_rankOneFiducial axioms = {sorted(sics_axs)}")

    print("\n=== [3/4] Patch & build Imscribing.Millennium.SICToOpenQuantum23 ===")
    patch_sic_to_oq23()
    try:
        run(["lake", "build", "Imscribing.Millennium.SICToOpenQuantum23"])
    except Exception as exc:
        print(f"Build failed ({exc}); restoring backup from {TARGET.with_suffix('.lean.bak')}", file=sys.stderr)
        shutil.copy2(TARGET.with_suffix(".lean.bak"), TARGET)
        return 3

    print("\n=== [4/4] Verify zero extra axioms on SICToOpenQuantum23 ===")
    ax_oq = run(
        ["lake", "env", "lean", "--stdin"],
        stdin_text=(
            "import Imscribing.Millennium.SICToOpenQuantum23\n"
            "#print axioms Imscribing.Millennium.SICToOpenQuantum23.sicPOVM_Exists_to_OpenQuantum23\n"
            "#print axioms Imscribing.Millennium.SICToOpenQuantum23.isRSIC_one_to_OpenQuantum23\n"
            "#print axioms Imscribing.Millennium.SICToOpenQuantum23.all_open_quantum_23\n"
            "#print axioms Imscribing.Millennium.SICToOpenQuantum23.d12_open_quantum_23\n"
        ),
    )
    parsed_oq = parse_axioms(ax_oq.stdout)
    expected_syms = [
        "Imscribing.Millennium.SICToOpenQuantum23.sicPOVM_Exists_to_OpenQuantum23",
        "Imscribing.Millennium.SICToOpenQuantum23.isRSIC_one_to_OpenQuantum23",
        "Imscribing.Millennium.SICToOpenQuantum23.all_open_quantum_23",
        "Imscribing.Millennium.SICToOpenQuantum23.d12_open_quantum_23",
    ]
    bad = False
    for sym in expected_syms:
        axs = parsed_oq.get(sym)
        if axs is None or (axs - ALLOWED_AXIOMS):
            print(f"FAIL: {sym} -> {axs}", file=sys.stderr)
            bad = True
        else:
            print(f"PASS: {sym} -> {sorted(axs)}")
    if bad:
        return 4

    print("\n=== Remaining axiom/native_decide report in sibling files ===")
    if EMBEDDING.exists():
        emb_hits = len(re.findall(r"\bnative_decide\b", EMBEDDING.read_text()))
        print(f"- {EMBEDDING.relative_to(ROOT)}: {emb_hits} `native_decide` occurrences on disk (not imported by SICToOpenQuantum23 anymore).")
        if emb_hits:
            print("  (If you also want `SIC.D12.Embedding.crystal_forces_d12_sic` itself clean, overwrite it with your `K16Z` + `decide` version from 7:22 AM.)")
    if STARK.exists():
        stark_axs = re.findall(r"^axiom\s+(\S+)", STARK.read_text(), flags=re.M)
        print(f"- {STARK.relative_to(ROOT)}: {len(stark_axs)} Stark axioms ({', '.join(stark_axs)}); `all_open_quantum_23` bypasses all of them.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
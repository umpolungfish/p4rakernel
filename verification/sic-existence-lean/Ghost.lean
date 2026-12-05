import SICs.Principal.Construction.Existence
import SICs.Quantum.Fiducials
import SICs.Quantum.RSIC

/-!
# Ghost-matrix discharge at d = 2048

This module connects the vendored Ozols SIC-existence formalization
(`SIC.exists_rankOneFiducial`, itself proving the covariant Zauner conjecture of
[AFK25, Conjecture 1.3]) to the `GhostFiducialProjector` predicate consumed by
`p4ramill/Imscribing/Millennium/SIC_D2048_GhostMatrix.lean`.

The predicate is restated here verbatim (same four fields, same `xmat`/`zmat`
entrywise definitions as the p4ramill module: the cyclic shift
`(xmat d) i j = 1 iff i = j + 1 (mod d)` and the phase diagonal
`diag (ω_d ^ j)` with `ω_d = exp (2πi/d)`), and discharged: for every `d > 3`
there is a matrix `P` satisfying it, pulled from `SIC.exists_rankOneFiducial d`.

The only gap between the two formalizations is the displacement phase: Ozols'
`displacementOperator d (a, b) = ξ_d^(a·b) • (X^a Z^b)` carries the scalar
`ξ_d = -exp(πi/d)`, while the ghost predicate uses the bare `X^a Z^b`. Under
conjugation `D_p P D_p† = (ξ·ξ̄) • (A P A†) = A P A†` because `|ξ_d| = 1`, so the
trace overlap `Tr(D_p P D_p† P) = 1/(d+1)` from `SIC.rsic_trace_formula` lands
directly on the ghost predicate's overlap condition.

Attribution: the vendored `SICs` library is Maris Ozols' SIC-existence
formalization (Apache 2.0, see LICENSE and README.md). Everything in this file
is the bridge.
-/

namespace GhostVerify

open scoped Matrix
open SIC

noncomputable section

variable {d : ℕ} [NeZero d]

/-- `ω_d = exp (2πi/d)` — verbatim the p4ramill `omega_d`. -/
def omega (d : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))

/-- The cyclic shift matrix — verbatim the p4ramill `xmat`. -/
def xmat (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => if (i : ℕ) = ((j : ℕ) + 1) % d then 1 else 0

/-- The phase diagonal — verbatim the p4ramill `zmat`. -/
def zmat (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal fun j => omega d ^ (j : ℕ)

lemma omega_eq_standardRoot : omega d = standardRoot d := rfl

/-- p4ramill's `xmat` is Ozols' `shiftOperator` (same entrywise relation,
`Fin` arithmetic vs. `ℕ` modular arithmetic). -/
lemma xmat_eq_shiftOperator : xmat d = shiftOperator d := by
  ext i j
  simp only [xmat, shiftOperator, Matrix.of_apply]
  have h : (i : Fin d) = j + 1 ↔ (i : ℕ) = ((j : ℕ) + 1) % d := by
    rw [Fin.ext_iff, Fin.val_add_one]
  rw [h]

/-- p4ramill's `zmat` is Ozols' `phaseOperator`. -/
lemma zmat_eq_phaseOperator : zmat d = phaseOperator d := by
  ext i j
  simp only [zmat, phaseOperator, omega_eq_standardRoot, Matrix.diagonal,
    Matrix.of_apply]

/-- The displacement phase is unit-modulus, so `c * conj c = 1` for every
natural power of it. -/
lemma phase_conj_mul (n : ℕ) :
    displacementPhase d ^ n * star (displacementPhase d ^ n) = 1 := by
  have h1 : ‖displacementPhase d ^ n‖ = 1 := by
    rw [norm_pow]
    simp
  have h2 : displacementPhase d ^ n * star (displacementPhase d ^ n)
      = ((Complex.normSq (displacementPhase d ^ n) : ℝ) : ℂ) :=
    Complex.mul_conj _
  rw [Complex.normSq_eq_norm_sq] at h2
  simp [h1] at h2
  exact h2

/-- Conjugation by a unit-modulus scalar multiple is invisible to the
ghost-overlap trace: `Tr((c•A) P (c•A)† P) = (c * c̄) · Tr(A P A† P)`. -/
lemma trace_smul_conj (c : ℂ) (A P : Matrix (Fin d) (Fin d) ℂ) :
    ((c • A) * P * (c • A).conjTranspose * P).trace
      = (c * star c) * ((A * P * A.conjTranspose * P).trace) := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul_assoc, Matrix.smul_mul_assoc,
    Matrix.mul_smul, Matrix.smul_smul, Matrix.smul_mul_assoc, Matrix.trace_smul]
  ring

/-- The displacement operator `D_(a,b)` as a scalar multiple of the bare
`xmat^a * zmat^b` product. -/
lemma displacementOperator_eq (a b : Fin d) :
    displacementOperator d (a, b)
      = displacementPhase d ^ ((a : ℕ) * (b : ℕ))
        • (xmat d ^ (a : ℕ) * zmat d ^ (b : ℕ)) := by
  rw [displacementOperator, xmat_eq_shiftOperator, zmat_eq_phaseOperator]

/-- **The ghost-fiducial predicate** — the `GhostFiducialProjector` structure of
`p4ramill/Imscribing/Millennium/SIC_D2048_GhostMatrix.lean`, restated as a
conjunction. -/
def GhostProjectorPredicate (d : ℕ) [NeZero d]
    (P : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  P.conjTranspose = P
    ∧ P * P = P
    ∧ P.rank = 1
    ∧ ∀ a b : Fin d, (a, b) ≠ (0, 0) →
        (((xmat d ^ (a : ℕ) * zmat d ^ (b : ℕ)) * P
            * ((xmat d ^ (a : ℕ) * zmat d ^ (b : ℕ)).conjTranspose) * P).trace
          = 1 / ((d : ℂ) + 1)

/-- **Discharge**: every dimension above three admits a ghost-fiducial
projector, from the Ozols `SIC.exists_rankOneFiducial`. -/
theorem exists_ghostProjector (d : ℕ) [NeZero d] (hd : 3 < d) :
    ∃ P : Matrix (Fin d) (Fin d) ℂ, GhostProjectorPredicate d P := by
  obtain ⟨P₀, hF⟩ := exists_rankOneFiducial d (by omega)
  have hherm : P₀.conjTranspose = P₀ := hF.1.isHProjector.hermitian.eq
  have hidem : P₀ * P₀ = P₀ := by
    have h := hF.1.isHProjector.idempotent
    rwa [pow_two] at h
  refine ⟨P₀, hherm, hidem, hF.1.rank_eq, ?_⟩
  intro a b hab
  set A : Matrix (Fin d) (Fin d) ℂ :=
    xmat d ^ (a : ℕ) * zmat d ^ (b : ℕ) with hA
  have hp : (a, b) ≠ (0, 0) := by
    intro h
    exact hab (Prod.ext_iff.mp h).1
  have htr := rsic_trace_formula 1 (by omega) (WHCovariantFamily P₀) hF.2 (a, b) (0, 0) hp
  rw [if_neg hp, WHCovariantFamily_zero, WHCovariantFamily,
    displacementOperator_eq a b] at htr
  -- htr : Tr((c•A) P₀ (c•A)† P₀) = ((1 * (1 * d - 1) : ℝ) / (d^2 - 1) : ℂ)
  have hkey := trace_smul_conj (displacementPhase d ^ ((a : ℕ) * (b : ℕ))) A P₀
  rw [phase_conj_mul, one_mul] at hkey
  -- hkey : Tr(A P₀ A† P₀) = Tr((c•A) P₀ (c•A)† P₀)
  rw [← hA] at hkey ⊢
  rw [hkey, htr]
  -- arithmetic: ((d - 1 : ℝ) / (d^2 - 1 : ℝ) : ℂ) = 1 / ((d : ℂ) + 1)
  have hdne : (d : ℕ) ≠ 1 := by omega
  have hminus : ((d : ℂ) - 1) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hdne)
  push_cast
  rw [show ((d : ℂ) ^ 2 - 1) = ((d : ℂ) - 1) * ((d : ℂ) + 1) from by ring]
  rw [mul_div_mul_left _ _ hminus]

/-- **The d = 2048 instance**: the ghost-fiducial projector for the
GhostMatrix capstone exists, unconditionally, in the vendored v4.34.1
environment. -/
theorem ghostProjector_2048 :
    ∃ P : Matrix (Fin 2048) (Fin 2048) ℂ, GhostProjectorPredicate 2048 P :=
  exists_ghostProjector 2048 (by norm_num)

end GhostVerify

#!/usr/bin/env python3
from pathlib import Path
import sys

path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("Imscribing/Superoperator/SharedReality.lean")
text = path.read_text(encoding="utf-8")

MARKER = "/- STRENGTHENING BATCH 2026-12-24 -/"
if MARKER in text:
    print("Already patched.")
    raise SystemExit(0)

BLOCK1 = r"""
/- STRENGTHENING: WELD COMMUTANT & FP/EP PROJECTIONS -/

theorem vecNeg_neg : ∀ {n : Nat} (u : Vec R n), vecNeg (vecNeg u) = u
  | 0, .nil => rfl
  | _ + 1, .cons x xs => vecConsCongr (neg_neg x) (vecNeg_neg xs)

theorem matNeg_neg {m n : Nat} (A : Mat R m n) : matNeg (matNeg A) = A := by
  induction m with
  | zero => cases A; rfl
  | succ _ ihm =>
    cases A with | cons r rs => exact vecConsCongr (vecNeg_neg r) (ihm rs)

theorem matSub_self {m n : Nat} (A : Mat R m n) : matSub A A = matZero m n := by
  rw [matSub_eq_add_neg, matAdd_neg_cancel]

theorem vecStar_vecStar : ∀ {n : Nat} (u : Vec R n), vecStar (vecStar u) = u
  | 0, .nil => rfl
  | _ + 1, .cons x xs => vecConsCongr (star_star x) (vecStar_vecStar xs)

/-- η is itself a linear superoperator. -/
def etaWeldSuperop {d : Nat} (J : Mat R d d) : Superoperator R d where
  apply := etaWeld J
  map_add := by
    intro A B
    dsimp only [etaWeld]
    rw [matMul_add, matAdd_mul]
  map_smul := by
    intro c A
    dsimp only [etaWeld]
    rw [matMul_smul, matSmul_mul]

/-- Shared reality of the weld = commutant of J. -/
theorem mem_sharedReality_etaWeld_iff_comm {d : Nat} (J : Mat R d d)
    (hJ : matMul J J = matOne d) (A : Mat R d d) :
    (sharedRealitySubmodule (etaWeldSuperop J)).mem A ↔ matMul J A = matMul A J := by
  constructor
  · intro h
    change etaWeld J A = A at h
    have := congrArg (fun X => matMul X J) h
    dsimp only [etaWeld] at this
    rw [matMul_assoc, hJ, matMul_one] at this
    exact this
  · intro h
    change etaWeld J A = A
    dsimp only [etaWeld]
    rw [← matMul_assoc, h, matMul_assoc, hJ, matOne_mul]

theorem etaWeld_epPart {d : Nat} (J : Mat R d d) (hJ : matMul J J = matOne d)
    (A : Mat R d d) :
    etaWeld J (epPart J A) = matNeg (epPart J A) := by
  dsimp only [epPart, etaWeld]
  rw [matMul_smul, matSmul_mul]
  have h : matMul (matMul J (matSub A (matMul (matMul J A) J))) J =
      matSub (matMul (matMul J A) J) A := by
    rw [matMul_sub, matAdd_mul]
    have hneg : matMul (matNeg (matMul J (matMul (matMul J A) J))) J =
        matNeg (matMul (matMul J (matMul (matMul J A) J)) J) := by
      rw [matNeg_eq_smul_neg_one, matSmul_mul, ← matNeg_eq_smul_neg_one]
    rw [hneg, etaWeld_involutive J hJ A, matSub_eq_add_neg]
  rw [h, ← matNeg_smul, matNeg_sub]

theorem fpPart_idempotent {d : Nat} (J : Mat R d d) (hJ : matMul J J = matOne d)
    (A : Mat R d d) :
    fpPart J (fpPart J A) = fpPart J A := by
  dsimp only [fpPart]
  rw [etaWeld_fpPart J hJ A, matSmul_add, matAdd_matSmul_half_self]

theorem epPart_idempotent {d : Nat} (J : Mat R d d) (hJ : matMul J J = matOne d)
    (A : Mat R d d) :
    epPart J (epPart J A) = epPart J A := by
  dsimp only [epPart]
  rw [etaWeld_epPart J hJ A, matSub_eq_add_neg, matNeg_neg, matSmul_add,
    matAdd_matSmul_half_self]

theorem fpPart_epPart_zero {d : Nat} (J : Mat R d d) (hJ : matMul J J = matOne d)
    (A : Mat R d d) :
    fpPart J (epPart J A) = matZero d d := by
  dsimp only [fpPart]
  rw [etaWeld_epPart J hJ A, matAdd_neg_cancel, matSmul_zero]

theorem epPart_fpPart_zero {d : Nat} (J : Mat R d d) (hJ : matMul J J = matOne d)
    (A : Mat R d d) :
    epPart J (fpPart J A) = matZero d d := by
  dsimp only [epPart]
  rw [etaWeld_fpPart J hJ A, matSub_self, matSmul_zero]

theorem fpPart_of_comm {d : Nat} (J : Mat R d d) (hJ : matMul J J = matOne d)
    (A : Mat R d d) (h : matMul J A = matMul A J) :
    fpPart J A = A := by
  dsimp only [fpPart]
  have heta : etaWeld J A = A := by
    dsimp only [etaWeld]
    rw [← matMul_assoc, h, matMul_assoc, hJ, matMul_one]
  rw [heta, matSmul_add, matAdd_matSmul_half_self]

theorem epPart_of_comm {d : Nat} (J : Mat R d d) (hJ : matMul J J = matOne d)
    (A : Mat R d d) (h : matMul J A = matMul A J) :
    epPart J A = matZero d d := by
  dsimp only [epPart]
  have heta : etaWeld J A = A := by
    dsimp only [etaWeld]
    rw [← matMul_assoc, h, matMul_assoc, hJ, matMul_one]
  rw [heta, matSub_self, matSmul_zero]

theorem fpPart_of_anticomm {d : Nat} (J : Mat R d d) (hJ : matMul J J = matOne d)
    (A : Mat R d d) (h : matMul J A = matNeg (matMul A J)) :
    fpPart J A = matZero d d := by
  dsimp only [fpPart]
  have heta : etaWeld J A = matNeg A := by
    dsimp only [etaWeld]
    rw [h, matNeg_eq_smul_neg_one, matSmul_mul, matMul_assoc, hJ, matMul_one,
      ← matNeg_eq_smul_neg_one]
  rw [heta, matAdd_neg_cancel, matSmul_zero]

theorem epPart_of_anticomm {d : Nat} (J : Mat R d d) (hJ : matMul J J = matOne d)
    (A : Mat R d d) (h : matMul J A = matNeg (matMul A J)) :
    epPart J A = A := by
  dsimp only [epPart]
  have heta : etaWeld J A = matNeg A := by
    dsimp only [etaWeld]
    rw [h, matNeg_eq_smul_neg_one, matSmul_mul, matMul_assoc, hJ, matMul_one,
      ← matNeg_eq_smul_neg_one]
  rw [heta, matSub_eq_add_neg, matNeg_neg, matSmul_add, matAdd_matSmul_half_self]
"""

BLOCK2 = r"""
/- STRENGTHENING: TRIVIAL SUPEROPERATORS, CONSENSUS LAWS, GROUPOID LAWS -/

def idSuperop (d : Nat) : Superoperator R d where
  apply := fun A => A
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

theorem mem_sharedReality_id {d : Nat} (ρ : Mat R d d) :
    (sharedRealitySubmodule (idSuperop d)).mem ρ := rfl

def zeroSuperop (d : Nat) : Superoperator R d where
  apply := fun _ => matZero d d
  map_add := by intro A B; rw [matZero_add]
  map_smul := by intro c A; rw [matSmul_zero]

theorem mem_sharedReality_zero {d : Nat} (ρ : Mat R d d) :
    (sharedRealitySubmodule (zeroSuperop d)).mem ρ ↔ ρ = matZero d d := by
  constructor
  · intro h; exact h.symm
  · intro h; rw [h]

theorem intersubjectiveConsensus_comm {d : Nat} (E₁ E₂ : Superoperator R d)
    (ρ : Mat R d d) :
    (intersubjectiveConsensus E₁ E₂).mem ρ ↔ (intersubjectiveConsensus E₂ E₁).mem ρ := by
  constructor
  · intro h; exact ⟨h.2, h.1⟩
  · intro h; exact ⟨h.2, h.1⟩

theorem intersubjectiveConsensus_idem {d : Nat} (E : Superoperator R d)
    (ρ : Mat R d d) :
    (intersubjectiveConsensus E E).mem ρ ↔ (sharedRealitySubmodule E).mem ρ := by
  constructor
  · intro h; exact h.1
  · intro h; exact ⟨h, h⟩

theorem compTransition_id_left {d : Nat} (T : ObserverTransition R d) (ρ : Mat R d d) :
    (compTransition (idTransition d) T).toFun ρ = T.toFun ρ := rfl

theorem compTransition_id_right {d : Nat} (T : ObserverTransition R d) (ρ : Mat R d d) :
    (compTransition T (idTransition d)).toFun ρ = T.toFun ρ := rfl

theorem invTransition_involutive {d : Nat} (T : ObserverTransition R d) (ρ : Mat R d d) :
    (invTransition (invTransition T)).toFun ρ = T.toFun ρ := rfl

theorem compTransition_assoc {d : Nat} (T₃ T₂ T₁ : ObserverTransition R d)
    (ρ : Mat R d d) :
    (compTransition T₃ (compTransition T₂ T₁)).toFun ρ =
    (compTransition (compTransition T₃ T₂) T₁).toFun ρ := rfl
"""

BLOCK3 = r"""
/- STRENGTHENING: F9 FIELD INVERSE -/

def inv : F9 → F9
  | ⟨.z, .z⟩ => ⟨.z, .z⟩
  | ⟨.o, .z⟩ => ⟨.o, .z⟩
  | ⟨.t, .z⟩ => ⟨.t, .z⟩
  | ⟨.z, .o⟩ => ⟨.z, .t⟩
  | ⟨.z, .t⟩ => ⟨.z, .o⟩
  | ⟨.o, .o⟩ => ⟨.t, .o⟩
  | ⟨.o, .t⟩ => ⟨.t, .t⟩
  | ⟨.t, .o⟩ => ⟨.o, .o⟩
  | ⟨.t, .t⟩ => ⟨.o, .t⟩

theorem mul_inv_cancel (a : F9) (h : a ≠ zero) : mul a (inv a) = one := by
  rcases a with ⟨a1, a2⟩
  cases a1 <;> cases a2 <;> first | exact (h rfl).elim | rfl

theorem inv_mul_cancel (a : F9) (h : a ≠ zero) : mul (inv a) a = one := by
  rw [mul_comm, mul_inv_cancel a h]
"""

BLOCK4 = r"""
/- STRENGTHENING: BELL DENSITY TENSOR HERMITIAN -/

theorem bellDensityTensor_hermitian :
    matConjTranspose bellDensityTensor = bellDensityTensor := by
  dsimp only [bellDensityTensor]
  rw [matConjTranspose_outerProd, vecStar_vecStar]
"""

def insert_before_part(text: str, title: str, insertion: str) -> str:
    title_idx = text.index(title)
    start_idx = text.rfind("/-!", 0, title_idx)
    if start_idx == -1:
        raise RuntimeError(f"Header not found for {title}")
    return text[:start_idx] + insertion + "\n\n" + text[start_idx:]

def insert_before_literal(text: str, literal: str, insertion: str) -> str:
    idx = text.index(literal)
    return text[:idx] + insertion + "\n\n" + text[idx:]

text = insert_before_part(
    text,
    "PART 3: THE UNIVERSAL DUAL-FRAME RECONSTRUCTION (MACHIAN HOLONOMY)",
    MARKER + "\n\n" + BLOCK1.strip("\n"),
)

text = insert_before_part(
    text,
    "PART 5: THE TENSOR WIRE THEOREM (ENTANGLEMENT WITHOUT COLLAPSE)",
    BLOCK2.strip("\n"),
)

text = insert_before_literal(
    text,
    "end SharedRealityCore",
    BLOCK4.strip("\n"),
)

text = insert_before_literal(
    text,
    "end F9",
    BLOCK3.strip("\n"),
)

path.write_text(text, encoding="utf-8")
print(f"Patched {path}")
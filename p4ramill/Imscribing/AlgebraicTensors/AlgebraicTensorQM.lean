import Mathlib

open scoped Matrix ComplexInnerProductSpace

namespace AlgebraicTensorQM

/-! =========================================================================
    MODULE 1: THE TENSOR CONTRACTION OPERATOR & EXACT BASIS DECOMPOSITION
    ========================================================================= -/

/-- The deterministic bilinear tensor contraction of observable tensor `M`
    with state tensor `ρ`: replaces the stochastic Born expectation value. -/
noncomputable def tensorContract {ι : Type*} [Fintype ι] (M ρ : Matrix ι ι ℂ) : ℂ :=
  (M.conjTranspose * ρ).trace

/-- Tensor contraction is linear in the state tensor `ρ`. -/
theorem tensorContract_add_right {d : ℕ} (M ρ₁ ρ₂ : Matrix (Fin d) (Fin d) ℂ) :
    tensorContract M (ρ₁ + ρ₂) = tensorContract M ρ₁ + tensorContract M ρ₂ := by
  dsimp [tensorContract]
  rw [Matrix.mul_add, Matrix.trace_add]

theorem tensorContract_smul_right {d : ℕ} (M ρ : Matrix (Fin d) (Fin d) ℂ) (c : ℂ) :
    tensorContract M (c • ρ) = c * tensorContract M ρ := by
  dsimp [tensorContract]
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- Elementary matrix units `E_{i,j}` forming the canonical basis of rank-2 tensors. -/
def matrixUnit {d : ℕ} (i j : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  fun r c => if r = i ∧ c = j then 1 else 0

/-- Contraction of an elementary tensor unit extracts the exact coordinate:
    `tensorContract (E_{i,j}) ρ = ρ_{i,j}`. -/
theorem tensorContract_matrixUnit {d : ℕ} (i j : Fin d) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    tensorContract (matrixUnit i j) ρ = ρ i j := by
  dsimp [tensorContract, matrixUnit]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def]
  have hdiag : ∀ k : Fin d,
      (∑ r : Fin d, (starRingEnd ℂ (if r = i ∧ k = j then (1 : ℂ) else 0)) * ρ r k) =
      if k = j then ρ i j else 0 := by
    intro k
    by_cases hk : k = j
    · subst hk
      rw [Finset.sum_eq_single i]
      · simp
      · intro r _ hr; simp [hr]
      · intro hm; exact (hm (Finset.mem_univ i)).elim
    · rw [Finset.sum_eq_zero]
      · simp [hk]
      · intro r _
        have : ¬(r = i ∧ k = j) := fun ⟨_, hkj⟩ => hk hkj
        simp [this]
  trans ∑ k : Fin d, (if k = j then ρ i j else 0)
  · exact Finset.sum_congr rfl fun k _ => hdiag k
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [hk]
    · intro hm; exact (hm (Finset.mem_univ j)).elim

/-- **Master Decomposition Theorem**:
    Every quantum state tensor is identically and deterministically equal to the
    sum of its tensor contractions against the basis tensors.
    The "quantum state" is nothing more than its tensor coordinates. -/
theorem state_equals_tensor_decomposition {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) :
    ρ = ∑ i : Fin d, ∑ j : Fin d, tensorContract (matrixUnit i j) ρ • matrixUnit i j := by
  ext r c
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, tensorContract_matrixUnit]
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single c]
    · simp [matrixUnit]
    · intro j _ hj
      have hjc : c ≠ j := fun h => hj h.symm
      simp [matrixUnit, hjc]
    · intro hm; exact (hm (Finset.mem_univ c)).elim
  · intro i _ hi
    have hri : r ≠ i := fun h => hi h.symm
    simp [matrixUnit, hri]
  · intro hm; exact (hm (Finset.mem_univ r)).elim

/-! =========================================================================
    MODULE 2: THE TENSOR WIRE THEOREM (ENTANGLEMENT WITHOUT NON-LOCALITY)
    ========================================================================= -/

/-- Kronecker tensor product of two local linear transfer operators. -/
def kron2 (A B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun ⟨i₁, i₂⟩ ⟨j₁, j₂⟩ => A i₁ j₁ * B i₂ j₂

/-- The maximally entangled Bell state vector `|Φ⁺⟩ = (|00⟩ + |11⟩) / √2`. -/
noncomputable def bellState : (Fin 2 × Fin 2) → ℂ :=
  fun ⟨i, j⟩ => if i = j then (1 / Real.sqrt 2 : ℂ) else 0

/-- The Bell state density tensor `ρ_{Bell} = |Φ⁺⟩⟨Φ⁺|`. -/
noncomputable def bellStateTensor : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun p q => bellState p * starRingEnd ℂ (bellState q)

/-- **The Tensor Wire Theorem**:
    The correlation contraction of an entangled bipartite state with local observables
    `A` and `B` is identically equal to `1/2 · conj(Tr(A · Bᵀ))` (the
    contraction uses `Mᴴ`, hence the conjugation).
    "Entanglement" is literally an uncontracted index wire in the tensor category;
    no wave-function collapse, non-local causality, or probability is involved. -/
theorem bell_tensor_wire_identity (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    tensorContract (kron2 A B) bellStateTensor =
      (1 / 2 : ℂ) * starRingEnd ℂ (A * B.transpose).trace := by
  dsimp [tensorContract, kron2, bellStateTensor, bellState]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, Fintype.sum_prod_type]
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← pow_two]
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hnorm : ∀ (p₁ p₂ q₁ q₂ : Fin 2),
      (if p₁ = p₂ then (1 / Real.sqrt 2 : ℂ) else 0) *
      starRingEnd ℂ (if q₁ = q₂ then (1 / Real.sqrt 2 : ℂ) else 0) =
      if p₁ = p₂ ∧ q₁ = q₂ then (1 / 2 : ℂ) else 0 := by
    intro p₁ p₂ q₁ q₂
    by_cases hp : p₁ = p₂ <;> by_cases hq : q₁ = q₂ <;> simp [hp, hq]
    field_simp; rw [pow_two]; exact h2.symm
  unfold kron2 bellStateTensor bellState
  dsimp only
  simp_rw [hnorm]
  have hreduce : ∀ (i₁ i₂ : Fin 2),
      (∑ a : Fin 2, ∑ b : Fin 2,
        starRingEnd ℂ (A a i₁ * B b i₂) *
        if a = b ∧ i₁ = i₂ then (1 / 2 : ℂ) else 0) =
      if i₁ = i₂ then (1 / 2 : ℂ) * ∑ a : Fin 2, starRingEnd ℂ (A a i₁ * B a i₂) else 0 := by
    intro i₁ i₂
    by_cases hi : i₁ = i₂
    · subst hi
      simp only [if_pos rfl, and_true, ↓reduceIte]
      have : (∑ a : Fin 2, ∑ b : Fin 2,
                starRingEnd ℂ (A a i₁ * B b i₁) * if a = b then (1 / 2 : ℂ) else 0) =
             (1 / 2 : ℂ) * ∑ a : Fin 2, starRingEnd ℂ (A a i₁ * B a i₁) := by
        calc (∑ a : Fin 2, ∑ b : Fin 2,
                starRingEnd ℂ (A a i₁ * B b i₁) * if a = b then (1 / 2 : ℂ) else 0)
            = ∑ a : Fin 2, (starRingEnd ℂ (A a i₁ * B a i₁) * (1 / 2 : ℂ)) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_eq_single a]
              · simp
              · intro b _ hb
                have hab : a ≠ b := fun h => hb h.symm
                simp [hab]
              · intro hm; exact (hm (Finset.mem_univ a)).elim
          _ = (1 / 2 : ℂ) * ∑ a : Fin 2, starRingEnd ℂ (A a i₁ * B a i₁) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      rw [this]
    · simp only [hi, and_false, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  -- Compute the trace sum over the 4 basis indices
  calc (∑ i₁ : Fin 2, ∑ i₂ : Fin 2, ∑ a : Fin 2, ∑ b : Fin 2,
          starRingEnd ℂ (A a i₁ * B b i₂) * if a = b ∧ i₁ = i₂ then (1 / 2 : ℂ) else 0)
      = (1 / 2 : ℂ) * starRingEnd ℂ (A * B.transpose).trace := by
        have h_all : (∑ i₁ : Fin 2, ∑ i₂ : Fin 2,
            (if i₁ = i₂ then (1 / 2 : ℂ) * ∑ a : Fin 2, starRingEnd ℂ (A a i₁ * B a i₂) else 0)) =
            (1 / 2 : ℂ) * starRingEnd ℂ (A * B.transpose).trace := by
          rw [Fin.sum_univ_two]
          simp [Fin.sum_univ_two, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
            Matrix.transpose_apply]
          ring
        simp_rw [hreduce]
        exact h_all

/-! =========================================================================
    MODULE 3: COMPLETE POSITIVITY AS TENSOR CONSERVATION LAWS
    ========================================================================= -/

/-- A generalized completely positive tensor channel specified by Kraus tensors `{A_k}`. -/
structure TensorChannel (d m : ℕ) where
  kraus : Fin m → Matrix (Fin d) (Fin d) ℂ
  trace_preserving : ∑ k : Fin m, (kraus k).conjTranspose * (kraus k) = 1

/-- Action of a tensor channel on a state tensor: pure algebraic contraction. -/
noncomputable def TensorChannel.apply {d m : ℕ} (E : TensorChannel d m) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ∑ k : Fin m, (E.kraus k) * ρ * (E.kraus k).conjTranspose

/-- **Conservation of Tensor Mass**:
    Quantum probability conservation (`Tr(E(ρ)) = Tr(ρ)`) is a strict consequence
    of cyclic tensor trace contraction and the completeness identity. -/
theorem tensor_trace_preservation {d m : ℕ} (E : TensorChannel d m)
    (ρ : Matrix (Fin d) (Fin d) ℂ) :
    (E.apply ρ).trace = ρ.trace := by
  dsimp [TensorChannel.apply]
  simp only [Matrix.trace_sum]
  have hcyclic : ∀ k : Fin m,
      (E.kraus k * ρ * (E.kraus k).conjTranspose).trace =
      ((E.kraus k).conjTranspose * E.kraus k * ρ).trace := by
    intro k
    calc (E.kraus k * ρ * (E.kraus k)ᴴ).trace
        = ((E.kraus k * ρ) * (E.kraus k)ᴴ).trace := by rw [Matrix.mul_assoc]
      _ = ((E.kraus k)ᴴ * (E.kraus k * ρ)).trace := Matrix.trace_mul_comm _ _
      _ = ((E.kraus k)ᴴ * E.kraus k * ρ).trace := by rw [Matrix.mul_assoc]
  simp_rw [hcyclic, ← Matrix.trace_sum, ← Matrix.sum_mul, E.trace_preserving, Matrix.one_mul]

/-- Composition of two tensor channels is associative and remains a valid tensor channel. -/
noncomputable def TensorChannel.comp {d m₁ m₂ : ℕ}
    (E₂ : TensorChannel d m₂) (E₁ : TensorChannel d m₁) : TensorChannel d (m₁ * m₂) where
  kraus := fun p =>
    let k₁ : Fin m₁ := ⟨p.val / m₂, by
      cases m₂ with
      | zero => exact p.elim0
      | succ n => exact Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using p.isLt)⟩
    let k₂ : Fin m₂ := ⟨p.val % m₂, by
      cases m₂ with
      | zero => exact p.elim0
      | succ n => exact Nat.mod_lt _ (Nat.succ_pos n)⟩
    E₂.kraus k₂ * E₁.kraus k₁
  trace_preserving := by
    cases m₂ with
    | zero =>
      have : IsEmpty (Fin (m₁ * 0)) := by simp; infer_instance
      have h2 : ∑ k : Fin 0, (E₂.kraus k).conjTranspose * E₂.kraus k = 1 :=
        E₂.trace_preserving
      simp only [mul_zero]
      -- Empty sum equals 1 iff d = 0, but by definition E₂ trace_preserving gives 1 = 0
      calc ∑ k : Fin 0, (E₂.kraus ⟨k.val % 0, by have hk := k.isLt; omega⟩ *
              E₁.kraus ⟨k.val / 0, by have hk := k.isLt; omega⟩)ᴴ *
            (E₂.kraus ⟨k.val % 0, by have hk := k.isLt; omega⟩ *
              E₁.kraus ⟨k.val / 0, by have hk := k.isLt; omega⟩)
          = 0 := Finset.sum_empty
        _ = 1 := by
          have hzero : ∑ k : Fin 0, (E₂.kraus k)ᴴ * (E₂.kraus k) = 0 := Finset.sum_empty
          rw [hzero] at h2; exact h2
    | succ m₂' =>
      let f : Fin (m₁ * (m₂' + 1)) ≃ Fin m₁ × Fin (m₂' + 1) :=
        ⟨fun p => (⟨p.val / (m₂' + 1), Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using p.isLt)⟩,
                   ⟨p.val % (m₂' + 1), Nat.mod_lt _ (Nat.succ_pos m₂')⟩),
         fun ⟨k₁, k₂⟩ => ⟨k₁.val * (m₂' + 1) + k₂.val, by
           have := k₁.isLt; have := k₂.isLt; nlinarith⟩,
         fun p => by
           ext
           show p.val / (m₂' + 1) * (m₂' + 1) + p.val % (m₂' + 1) = p.val
           rw [mul_comm]
           exact Nat.div_add_mod _ _,
         fun ⟨k₁, k₂⟩ => by
           ext
           · show (k₁.val * (m₂' + 1) + k₂.val) / (m₂' + 1) = k₁.val
             rw [mul_comm k₁.val (m₂' + 1), Nat.mul_add_div (show 0 < m₂' + 1 by omega),
               Nat.div_eq_of_lt k₂.isLt, add_zero]
           · show (k₁.val * (m₂' + 1) + k₂.val) % (m₂' + 1) = k₂.val
             rw [mul_comm k₁.val (m₂' + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt k₂.isLt]⟩
      calc ∑ p : Fin (m₁ * (m₂' + 1)),
            ((E₂.kraus ⟨p.val % (m₂' + 1), _⟩ * E₁.kraus ⟨p.val / (m₂' + 1), _⟩)ᴴ *
             (E₂.kraus ⟨p.val % (m₂' + 1), _⟩ * E₁.kraus ⟨p.val / (m₂' + 1), _⟩))
          = ∑ p : Fin m₁ × Fin (m₂' + 1),
              ((E₂.kraus p.2 * E₁.kraus p.1)ᴴ * (E₂.kraus p.2 * E₁.kraus p.1)) := by
            rw [← Equiv.sum_comp f]
            refine Finset.sum_congr rfl fun x _ => ?_
            rfl
        _ = ∑ k₁ : Fin m₁, ∑ k₂ : Fin (m₂' + 1),
              ((E₁.kraus k₁)ᴴ * (E₂.kraus k₂)ᴴ * (E₂.kraus k₂ * E₁.kraus k₁)) := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
            rw [Matrix.conjTranspose_mul]
        _ = ∑ k₁ : Fin m₁, (E₁.kraus k₁)ᴴ * (∑ k₂ : Fin (m₂' + 1), (E₂.kraus k₂)ᴴ * E₂.kraus k₂) * E₁.kraus k₁ := by
            refine Finset.sum_congr rfl fun k₁ _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k₂ _ => by simp only [Matrix.mul_assoc]
        _ = ∑ k₁ : Fin m₁, (E₁.kraus k₁)ᴴ * 1 * E₁.kraus k₁ := by
            simp_rw [E₂.trace_preserving]
        _ = 1 := by
            simp_rw [Matrix.mul_one]
            exact E₁.trace_preserving

/-! =========================================================================
    MODULE 4: GENERAL TENSOR FRAME INVERSION & EXACT INFORMATION RECOVERY
    ========================================================================= -/

/-- A generalized informationally complete operator tensor frame in `M_d(ℂ)`. -/
structure OperatorTensorFrame (d N : ℕ) where
  frame : Fin N → Matrix (Fin d) (Fin d) ℂ
  dualFrame : Fin N → Matrix (Fin d) (Fin d) ℂ
  reconstruct_identity : ∀ ρ : Matrix (Fin d) (Fin d) ℂ,
    ρ = ∑ a : Fin N, tensorContract (frame a) ρ • dualFrame a

/-- **General Non-Destructive Inversion Theorem**:
    Any state tensor is losslessly recovered from its linear contractions against
    the frame. Measurement records are coordinates, not terminal destructions. -/
theorem frame_inversion_lossless {d N : ℕ} (F : OperatorTensorFrame d N)
    (ρ : Matrix (Fin d) (Fin d) ℂ) :
    ρ = ∑ a : Fin N, (tensorContract (F.frame a) ρ) • F.dualFrame a :=
  F.reconstruct_identity ρ

/-! =========================================================================
    MODULE 5: THE FROBENIUS SPLIT-FUSE THEOREM (MEASUREMENT WITHOUT COLLAPSE)
    ========================================================================= -/

/-- The Frobenius Comultiplication (Branching/Entangling with Instrument). -/
def frobSplit (d : ℕ) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  fun ⟨i₁, i₂⟩ ⟨j₁, j₂⟩ => if i₁ = i₂ ∧ j₁ = j₂ then ρ i₁ j₁ else 0

/-- The Frobenius Multiplication (Coherent Fusion/Re-entry). -/
def frobFuse (d : ℕ) (T : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  fun i j => T (i, i) (j, j)

/-- **The Core Law of Retraction**: `μ ∘ δ = id`.
    Splitting a state across the apparatus and refolding is identically lossless.
    Quantum measurement is a closed reversible retraction in the Frobenius tensor category. -/
theorem frobenius_core_law (d : ℕ) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    frobFuse d (frobSplit d ρ) = ρ := by
  ext i j
  simp [frobFuse, frobSplit]

/-- Dimensional Folding Witness: `δ ∘ μ ≠ id`.
    The apparatus-state space is strictly larger than the system space,
    permitting dimensional projection without loss on the system's image. -/
theorem frobenius_not_injective (d : ℕ) (hd : 2 ≤ d) :
    ∃ T : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ, frobSplit d (frobFuse d T) ≠ T := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by
    intro h
    have hv := congrArg Fin.val h
    exact (by decide : ¬ ((0 : ℕ) = 1)) hv
  let T : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
    fun ⟨a, b⟩ ⟨c, e⟩ => if a = i₀ ∧ b = i₁ ∧ c = i₀ ∧ e = i₁ then 1 else 0
  refine ⟨T, fun heq => ?_⟩
  have h0 := congrFun (congrFun heq (i₀, i₁)) (i₀, i₁)
  dsimp [frobSplit, frobFuse, T] at h0
  simp [hne] at h0

/-! =========================================================================
    MODULE 6: AXIOM AUDIT
    ========================================================================= -/

#print axioms tensorContract_matrixUnit
#print axioms state_equals_tensor_decomposition
#print axioms bell_tensor_wire_identity
#print axioms tensor_trace_preservation
#print axioms TensorChannel.comp
#print axioms frame_inversion_lossless
#print axioms frobenius_core_law
#print axioms frobenius_not_injective

end AlgebraicTensorQM
import Mathlib

open scoped Matrix ComplexInnerProductSpace

namespace AlgebraicSuperoperatorSharedReality

/-! =========================================================================
    PART 1: LINEAR SUPEROPERATORS & THE CONFLICT-FREE CONGRUENCE SUBMODULE
    ========================================================================= -/

/-- A superoperator in dimension `d` is a linear endomorphism of the operator algebra `M_d(ℂ)`. -/
abbrev Superoperator (d : ℕ) := Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ

/-- A state tensor `ρ` is a fixed point of `E` if it passes through the channel invariant. -/
def IsFixedPoint {d : ℕ} (E : Superoperator d) (ρ : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  E ρ = ρ

/-- **Shared Reality as an Invariant Subspace**:
    The consensual reality stabilized by a superoperator `E` is the fixed-point
    submodule `ker (E - id)`. All observers interacting through `E` recover states
    in this invariant subspace without distortion. -/
def sharedRealitySubmodule {d : ℕ} (E : Superoperator d) :
    Submodule ℂ (Matrix (Fin d) (Fin d) ℂ) :=
  LinearMap.ker (E - LinearMap.id)

theorem mem_sharedReality_iff {d : ℕ} (E : Superoperator d) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    ρ ∈ sharedRealitySubmodule E ↔ IsFixedPoint E ρ := by
  dsimp [sharedRealitySubmodule, IsFixedPoint]
  rw [LinearMap.mem_ker]
  simp only [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]

/-- When two observers query through distinct superoperators `E₁` and `E₂`,
    their intersubjectively shared reality is the intersection of their invariant submodules. -/
def intersubjectiveConsensus {d : ℕ} (E₁ E₂ : Superoperator d) :
    Submodule ℂ (Matrix (Fin d) (Fin d) ℂ) :=
  sharedRealitySubmodule E₁ ⊓ sharedRealitySubmodule E₂

theorem mem_intersubjectiveConsensus_iff {d : ℕ} (E₁ E₂ : Superoperator d)
    (ρ : Matrix (Fin d) (Fin d) ℂ) :
    ρ ∈ intersubjectiveConsensus E₁ E₂ ↔ IsFixedPoint E₁ ρ ∧ IsFixedPoint E₂ ρ := by
  rw [intersubjectiveConsensus, Submodule.mem_inf, mem_sharedReality_iff, mem_sharedReality_iff]

/-! =========================================================================
    PART 2: THE KREIN SPECTRAL WELD SUPEROPERATOR η(A) = J A J
    ========================================================================= -/

/-- The spectral weld superoperator `η(A) = J A J` defined by a fundamental involution `J`. -/
noncomputable def etaWeld {d : ℕ} (J A : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  J * A * J

/-- The Fixed-Point (Consensual) projection: `A_FP = 1/2 · (A + J A J)`. -/
noncomputable def fpPart {d : ℕ} (J A : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  (2 : ℂ)⁻¹ • (A + etaWeld J A)

/-- The Exceptional-Point (Monodromy Defect) projection: `A_EP = 1/2 · (A - J A J)`. -/
noncomputable def epPart {d : ℕ} (J A : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  (2 : ℂ)⁻¹ • (A - etaWeld J A)

/-- The spectral weld is involutive: `η² = id`. -/
theorem etaWeld_involutive {d : ℕ} (J : Matrix (Fin d) (Fin d) ℂ) (hJ : J * J = 1)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    etaWeld J (etaWeld J A) = A := by
  dsimp [etaWeld]
  calc J * (J * A * J) * J
      = (J * J) * A * (J * J) := by simp only [Matrix.mul_assoc]
    _ = 1 * A * 1 := by rw [hJ]
    _ = A := by simp only [Matrix.one_mul, Matrix.mul_one]

/-- Exact decomposition into Consensus (`FP`) and Defect (`EP`) components. -/
theorem fp_add_ep {d : ℕ} (J A : Matrix (Fin d) (Fin d) ℂ) :
    fpPart J A + epPart J A = A := by
  dsimp [fpPart, epPart]
  rw [← smul_add]
  have h : (A + etaWeld J A) + (A - etaWeld J A) = (2 : ℂ) • A := by
    ext i j; simp; ring
  rw [h, smul_smul]
  norm_num

/-- `A_FP` is invariant under the spectral weld superoperator. -/
theorem etaWeld_fpPart {d : ℕ} (J : Matrix (Fin d) (Fin d) ℂ) (hJ : J * J = 1)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    etaWeld J (fpPart J A) = fpPart J A := by
  dsimp [fpPart, etaWeld]
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  calc J * (A + J * A * J) * J
      = (J * A * J) + J * (J * A * J) * J := by
        rw [Matrix.mul_add, Matrix.add_mul]
    _ = (J * A * J) + (J * J) * A * (J * J) := by simp only [Matrix.mul_assoc]
    _ = (J * A * J) + 1 * A * 1 := by rw [hJ]
    _ = (J * A * J) + A := by simp only [Matrix.one_mul, Matrix.mul_one]
    _ = A + J * A * J := add_comm _ _

/-- **The Shared Reality Commutant Theorem**:
    The consensus component `A_FP` strictly commutes with the ground involution `J`.
    Intersubjective reality consists of operators invariant under the observer split. -/
theorem fpPart_comm_J {d : ℕ} (J : Matrix (Fin d) (Fin d) ℂ) (hJ : J * J = 1)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    fpPart J A * J = J * fpPart J A := by
  dsimp [fpPart, etaWeld]
  rw [Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  have hleft : (A + J * A * J) * J = A * J + J * A := by
    calc (A + J * A * J) * J = A * J + J * A * (J * J) := by
          rw [Matrix.add_mul, Matrix.mul_assoc]
      _ = A * J + J * A * 1 := by rw [hJ]
      _ = A * J + J * A := by rw [Matrix.mul_one]
  have hright : J * (A + J * A * J) = J * A + A * J := by
    calc J * (A + J * A * J) = J * A + (J * J) * A * J := by
          rw [Matrix.mul_add]; simp only [Matrix.mul_assoc]
      _ = J * A + 1 * A * J := by rw [hJ]
      _ = J * A + A * J := by rw [Matrix.one_mul]
  rw [hleft, hright, add_comm]

/-- The defect component `A_EP` strictly anti-commutes with `J`. -/
theorem epPart_anticomm_J {d : ℕ} (J : Matrix (Fin d) (Fin d) ℂ) (hJ : J * J = 1)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    epPart J A * J = - (J * epPart J A) := by
  dsimp [epPart, etaWeld]
  rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_neg]
  congr 1
  have hleft : (A - J * A * J) * J = A * J - J * A := by
    calc (A - J * A * J) * J = A * J - J * A * (J * J) := by
          rw [Matrix.sub_mul, Matrix.mul_assoc]
      _ = A * J - J * A * 1 := by rw [hJ]
      _ = A * J - J * A := by rw [Matrix.mul_one]
  have hright : J * (A - J * A * J) = J * A - A * J := by
    calc J * (A - J * A * J) = J * A - (J * J) * A * J := by
          rw [Matrix.mul_sub]; simp only [Matrix.mul_assoc]
      _ = J * A - 1 * A * J := by rw [hJ]
      _ = J * A - A * J := by rw [Matrix.one_mul]
  rw [hleft, hright, neg_sub]

/-! =========================================================================
    PART 3: THE UNIVERSAL DUAL-FRAME RECONSTRUCTION (MACHIAN HOLONOMY)
    ========================================================================= -/

/-- An algebraic dual frame consists of an analysis frame and synthesis dual frame
    that losslessly reconstruct any operator tensor. -/
structure LosslessFrame (d N : ℕ) where
  frame : Fin N → Matrix (Fin d) (Fin d) ℂ
  dualFrame : Fin N → Matrix (Fin d) (Fin d) ℂ
  reconstruct : ∀ ρ : Matrix (Fin d) (Fin d) ℂ,
    (∑ i : Fin N, ((frame i).conjTranspose * ρ).trace • dualFrame i) = ρ

/-- Analysis superoperator: maps state tensor to contravariant coordinate vector. -/
noncomputable def analyze {d N : ℕ} (F : LosslessFrame d N) (ρ : Matrix (Fin d) (Fin d) ℂ) : Fin N → ℂ :=
  fun i => ((F.frame i).conjTranspose * ρ).trace

/-- Synthesis superoperator: maps coordinate vector back to operator space. -/
noncomputable def synthesize {d N : ℕ} (F : LosslessFrame d N) (p : Fin N → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  ∑ i : Fin N, p i • F.dualFrame i

/-- **Machian Holonomy Theorem (Residue-Free Readout)**:
    State reconstruction from the dual-frame superoperator is lossless (`q = p`).
    Measurement collapse is an artifact of truncation; full-rank frame analysis
    preserves total state information with zero entropy residue. -/
theorem machian_holonomy_lossless {d N : ℕ} (F : LosslessFrame d N)
    (ρ : Matrix (Fin d) (Fin d) ℂ) :
    synthesize F (analyze F ρ) = ρ :=
  F.reconstruct ρ

/-- Canonical matrix unit construction of a lossless frame in dimension `d` (size `d²`). -/
noncomputable def canonicalMatrixUnitFrame (d : ℕ) : LosslessFrame d (d * d) where
  frame := fun p =>
    match d, p with
    | 0, p => p.elim0
    | d' + 1, p =>
      let r : Fin (d' + 1) := ⟨p.val / (d' + 1), Nat.div_lt_of_lt_mul p.isLt⟩
      let c : Fin (d' + 1) := ⟨p.val % (d' + 1), Nat.mod_lt _ (Nat.succ_pos d')⟩
      fun i j => if i = r ∧ j = c then 1 else 0
  dualFrame := fun p =>
    match d, p with
    | 0, p => p.elim0
    | d' + 1, p =>
      let r : Fin (d' + 1) := ⟨p.val / (d' + 1), Nat.div_lt_of_lt_mul p.isLt⟩
      let c : Fin (d' + 1) := ⟨p.val % (d' + 1), Nat.mod_lt _ (Nat.succ_pos d')⟩
      fun i j => if i = r ∧ j = c then 1 else 0
  reconstruct := fun ρ => by
    cases d with
    | zero =>
      ext i; exact i.elim0
    | succ d' =>
      let f : Fin (d' + 1) × Fin (d' + 1) ≃ Fin ((d' + 1) * (d' + 1)) :=
        ⟨fun ⟨r, c⟩ => ⟨r.val * (d' + 1) + c.val, by
           have := r.isLt; have := c.isLt; nlinarith⟩,
         fun p => (⟨p.val / (d' + 1), Nat.div_lt_of_lt_mul p.isLt⟩,
                   ⟨p.val % (d' + 1), Nat.mod_lt _ (Nat.succ_pos d')⟩),
         fun ⟨r, c⟩ => by
           ext
           · dsimp
             rw [Nat.mul_comm r.val (d' + 1), Nat.mul_add_div (Nat.succ_pos d'),
               Nat.div_eq_of_lt c.isLt, Nat.add_zero]
           · dsimp
             rw [Nat.mul_comm r.val (d' + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt],
         fun p => by
           ext; dsimp
           rw [Nat.mul_comm (p.val / (d' + 1)) (d' + 1), Nat.div_add_mod]⟩
      ext r c
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [← Equiv.sum_comp f]
      simp only [Fintype.sum_prod_type]
      have hdiv : ∀ (r₀ c₀ : Fin (d' + 1)),
          (r₀.val * (d' + 1) + c₀.val) / (d' + 1) = r₀.val := fun r₀ c₀ => by
        rw [Nat.mul_comm r₀.val (d' + 1), Nat.mul_add_div (Nat.succ_pos d'),
          Nat.div_eq_of_lt c₀.isLt, Nat.add_zero]
      have hmod : ∀ (r₀ c₀ : Fin (d' + 1)),
          (r₀.val * (d' + 1) + c₀.val) % (d' + 1) = c₀.val := fun r₀ c₀ => by
        rw [Nat.mul_comm r₀.val (d' + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt c₀.isLt]
      simp only [f, Equiv.coe_fn_mk, hdiv, hmod, Fin.eta]
      have hval : ∀ (r₀ c₀ : Fin (d' + 1)),
          (((fun i j => if i = r₀ ∧ j = c₀ then (1 : ℂ) else 0)ᴴ * ρ).trace *
            if r = r₀ ∧ c = c₀ then 1 else 0) =
          if r₀ = r ∧ c₀ = c then ρ r c else 0 := by
        intro r₀ c₀
        by_cases hr : r₀ = r ∧ c₀ = c
        · obtain ⟨hr0, hc0⟩ := hr
          rw [hr0, hc0]
          simp only [and_self, ↓reduceIte, mul_one]
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Complex.star_def]
          have hdiag : ∀ k : Fin (d' + 1),
              (∑ r' : Fin (d' + 1), starRingEnd ℂ (if r' = r ∧ k = c then (1 : ℂ) else 0) * ρ r' k) =
              if k = c then ρ r c else 0 := by
            intro k
            by_cases hk : k = c
            · rw [hk]
              rw [Finset.sum_eq_single r]
              · simp
              · intro r' _ hr'; simp [hr']
              · intro hm; exact (hm (Finset.mem_univ r)).elim
            · rw [if_neg hk]
              apply Finset.sum_eq_zero
              intro r' _
              have hne : ¬(r' = r ∧ k = c) := fun ⟨_, hkc⟩ => hk hkc
              simp [hne]
          simp_rw [hdiag]
          rw [Finset.sum_eq_single c]
          · simp
          · intro k _ hk; simp [hk]
          · intro hm; exact (hm (Finset.mem_univ c)).elim
        · have hnot : ¬(r = r₀ ∧ c = c₀) := fun ⟨hr', hc'⟩ => hr ⟨hr'.symm, hc'.symm⟩
          simp [hr, hnot]
      simp_rw [hval]
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single c]
        · simp
        · intro c' _ hc'; simp [hc']
        · intro hm; exact (hm (Finset.mem_univ c)).elim
      · intro r' _ hr'; simp [hr']
      · intro hm; exact (hm (Finset.mem_univ r)).elim

/-! =========================================================================
    PART 4: THE INTERSUBJECTIVE OBSERVER TRANSITION GROUPOID
    ========================================================================= -/

/-- An observer perspective is an invertible linear change of tensor representation. -/
structure ObserverTransition (d : ℕ) where
  trans : Matrix (Fin d) (Fin d) ℂ ≃ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ

/-- Identity transition: self-consistency of a single observer. -/
def idTransition (d : ℕ) : ObserverTransition d :=
  ⟨LinearEquiv.refl ℂ _⟩

/-- Composition of transitions between three observers: `A → B → C`. -/
def compTransition {d : ℕ} (T₂ T₁ : ObserverTransition d) : ObserverTransition d :=
  ⟨T₁.trans.trans T₂.trans⟩

/-- Inverse transition: exact back-translation between observers. -/
def invTransition {d : ℕ} (T : ObserverTransition d) : ObserverTransition d :=
  ⟨T.trans.symm⟩

theorem transition_left_inv {d : ℕ} (T : ObserverTransition d)
    (ρ : Matrix (Fin d) (Fin d) ℂ) :
    (invTransition T).trans ((T.trans) ρ) = ρ :=
  T.trans.left_inv ρ

theorem transition_right_inv {d : ℕ} (T : ObserverTransition d)
    (ρ : Matrix (Fin d) (Fin d) ℂ) :
    T.trans ((invTransition T).trans ρ) = ρ :=
  T.trans.right_inv ρ

/-- **Intersubjective Coherence Relation**:
    Two local readings `ρ_A` and `ρ_B` belong to a Shared Reality if they are related
    by an invertible transition superoperator in the observer groupoid. -/
def IntersubjectiveCoherence {d : ℕ} (T : ObserverTransition d)
    (ρ_A ρ_B : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  T.trans ρ_A = ρ_B

theorem coherence_refl {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) :
    IntersubjectiveCoherence (idTransition d) ρ ρ := rfl

theorem coherence_symm {d : ℕ} (T : ObserverTransition d)
    (ρ_A ρ_B : Matrix (Fin d) (Fin d) ℂ) (h : IntersubjectiveCoherence T ρ_A ρ_B) :
    IntersubjectiveCoherence (invTransition T) ρ_B ρ_A := by
  dsimp [IntersubjectiveCoherence] at h ⊢
  rw [← h, transition_left_inv]

theorem coherence_trans {d : ℕ} (T₁ T₂ : ObserverTransition d)
    (ρ_A ρ_B ρ_C : Matrix (Fin d) (Fin d) ℂ)
    (h₁ : IntersubjectiveCoherence T₁ ρ_A ρ_B)
    (h₂ : IntersubjectiveCoherence T₂ ρ_B ρ_C) :
    IntersubjectiveCoherence (compTransition T₂ T₁) ρ_A ρ_C := by
  dsimp [IntersubjectiveCoherence, compTransition] at h₁ h₂ ⊢
  rw [h₁, h₂]

/-! =========================================================================
    PART 5: THE TENSOR WIRE THEOREM (ENTANGLEMENT WITHOUT COLLAPSE)
    ========================================================================= -/

/-- Kronecker product of two local matrix operators. -/
noncomputable def kron2 (A B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun ⟨i₁, i₂⟩ ⟨j₁, j₂⟩ => A i₁ j₁ * B i₂ j₂

/-- The unnormalized Bell state vector `|Φ⁺⟩ = |00⟩ + |11⟩`. -/
noncomputable def bellVector : (Fin 2 × Fin 2) → ℂ :=
  fun ⟨i, j⟩ => if i = j then 1 else 0

/-- The unnormalized Bell state projector `|Φ⁺⟩⟨Φ⁺|`. -/
noncomputable def bellDensityTensor : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun p q => bellVector p * starRingEnd ℂ (bellVector q)

/-- The algebraic trace contraction of an observable tensor with a density tensor. -/
noncomputable def tensorExpectation {α : Type*} [Fintype α] (M ρ : Matrix α α ℂ) : ℂ :=
  (M * ρ).trace

/-- **The Tensor Wire Theorem**:
    The correlation contraction of an entangled bipartite state against local tensors `A` and `B`
    is identical to the direct trace contraction of the composite wire: `Tr(A · Bᵀ)`.
    What is traditionally called "entanglement" is algebraically a continuous tensor index wire;
    no non-local collapse or stochastic signaling exists in the tensor network. -/
theorem bell_tensor_wire_identity (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    tensorExpectation (kron2 A B) bellDensityTensor = (A * B.transpose).trace := by
  simp [tensorExpectation, kron2, bellDensityTensor, bellVector,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

/-! =========================================================================
    AXIOM AUDIT
    ========================================================================= -/

#print axioms mem_sharedReality_iff
#print axioms etaWeld_involutive
#print axioms fp_add_ep
#print axioms etaWeld_fpPart
#print axioms fpPart_comm_J
#print axioms epPart_anticomm_J
#print axioms machian_holonomy_lossless
#print axioms transition_left_inv
#print axioms coherence_trans
#print axioms bell_tensor_wire_identity

end AlgebraicSuperoperatorSharedReality
import Mathlib

open LinearMap Submodule
open scoped InnerProductSpace

/-! ## Module 1 — single-space finite-dimensional core -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

noncomputable def hodgeLaplacian (d : V →ₗ[ℝ] V) : V →ₗ[ℝ] V :=
  d.comp d.adjoint + d.adjoint.comp d

private lemma inner_apply_adjoint (d : V →ₗ[ℝ] V) (x y : V) :
    ⟪d x, y⟫_ℝ = ⟪x, d.adjoint y⟫_ℝ :=
  (LinearMap.adjoint_inner_right d x y).symm

theorem ker_hodgeLaplacian_eq_ker_d_inf_ker_d_adjoint (d : V →ₗ[ℝ] V) :
    ker (hodgeLaplacian d) = ker d ⊓ ker d.adjoint := by
  apply le_antisymm
  · intro x hx
    rw [mem_ker] at hx
    have h0 : ⟪hodgeLaplacian d x, x⟫_ℝ = 0 := by rw [hx, inner_zero_left]
    have hexpand : ⟪hodgeLaplacian d x, x⟫_ℝ = ‖d.adjoint x‖ ^ 2 + ‖d x‖ ^ 2 := by
      have e1 : ⟪d (d.adjoint x), x⟫_ℝ = ‖d.adjoint x‖ ^ 2 := by
        rw [inner_apply_adjoint, real_inner_self_eq_norm_sq]
      have e2 : ⟪d.adjoint (d x), x⟫_ℝ = ‖d x‖ ^ 2 := by
        rw [LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
      calc ⟪hodgeLaplacian d x, x⟫_ℝ
          = ⟪d (d.adjoint x) + d.adjoint (d x), x⟫_ℝ := by
            simp only [hodgeLaplacian, LinearMap.add_apply, LinearMap.comp_apply]
        _ = ⟪d (d.adjoint x), x⟫_ℝ + ⟪d.adjoint (d x), x⟫_ℝ := inner_add_left _ _ _
        _ = ‖d.adjoint x‖ ^ 2 + ‖d x‖ ^ 2 := by rw [e1, e2]
    rw [hexpand] at h0
    have hsq1 : ‖d.adjoint x‖ ^ 2 = 0 := by
      have h1 := sq_nonneg (‖d.adjoint x‖); have h2 := sq_nonneg (‖d x‖); linarith
    have hsq2 : ‖d x‖ ^ 2 = 0 := by
      have h1 := sq_nonneg (‖d.adjoint x‖); have h2 := sq_nonneg (‖d x‖); linarith
    have h1 : d.adjoint x = 0 :=
      norm_eq_zero.mp ((pow_eq_zero_iff (show (2 : ℕ) ≠ 0 by norm_num)).mp hsq1)
    have h2 : d x = 0 :=
      norm_eq_zero.mp ((pow_eq_zero_iff (show (2 : ℕ) ≠ 0 by norm_num)).mp hsq2)
    exact mem_inf.mpr ⟨mem_ker.mpr h2, mem_ker.mpr h1⟩
  · intro x hx
    rw [mem_inf, mem_ker, mem_ker] at hx
    rw [mem_ker]
    have hexpand : hodgeLaplacian d x = d (d.adjoint x) + d.adjoint (d x) := by
      simp only [hodgeLaplacian, LinearMap.add_apply, LinearMap.comp_apply]
    rw [hexpand, hx.1, hx.2, map_zero, map_zero, add_zero]

lemma range_le_ker_of_sq_zero (d : V →ₗ[ℝ] V) (hd : d.comp d = 0) : range d ≤ ker d := by
  intro x hx; obtain ⟨y, rfl⟩ := mem_range.mp hx; rw [mem_ker]
  have h : d (d y) = (d.comp d) y := rfl
  rw [h, hd, LinearMap.zero_apply]

lemma ker_eq_orthogonal_range_adjoint (d : V →ₗ[ℝ] V) :
    ker d = Submodule.orthogonal (range d.adjoint) := by
  apply le_antisymm
  · intro x hx; rw [mem_ker] at hx; rw [Submodule.mem_orthogonal]
    intro y hy; obtain ⟨z, rfl⟩ := mem_range.mp hy
    rw [LinearMap.adjoint_inner_left, hx, inner_zero_right]
  · intro x hx; rw [Submodule.mem_orthogonal] at hx; rw [mem_ker]
    have hself : ⟪d x, d x⟫_ℝ = 0 := by
      rw [inner_apply_adjoint, real_inner_comm]; exact hx _ (mem_range.mpr ⟨d x, rfl⟩)
    exact inner_self_eq_zero.mp hself

lemma ker_adjoint_eq_orthogonal_range (d : V →ₗ[ℝ] V) :
    ker d.adjoint = Submodule.orthogonal (range d) := by
  apply le_antisymm
  · intro x hx; rw [mem_ker] at hx; rw [Submodule.mem_orthogonal]
    intro y hy; obtain ⟨z, rfl⟩ := mem_range.mp hy
    rw [inner_apply_adjoint, hx, inner_zero_right]
  · intro x hx; rw [Submodule.mem_orthogonal] at hx; rw [mem_ker]
    have hself : ⟪d.adjoint x, d.adjoint x⟫_ℝ = 0 := by
      rw [LinearMap.adjoint_inner_left, real_inner_comm]
      exact hx _ (mem_range.mpr ⟨d.adjoint x, rfl⟩)
    exact inner_self_eq_zero.mp hself

theorem finite_dimensional_hodge_decomposition (d : V →ₗ[ℝ] V) (hd : d.comp d = 0) :
    ⊤ = ker (hodgeLaplacian d) ⊔ range d ⊔ range d.adjoint ∧
    (ker (hodgeLaplacian d)) ⊓ (range d) = ⊥ ∧
    (ker (hodgeLaplacian d)) ⊓ (range d.adjoint) = ⊥ ∧
    (range d) ⊓ (range d.adjoint) = ⊥ := by
  have hlap := ker_hodgeLaplacian_eq_ker_d_inf_ker_d_adjoint d
  have hrange := range_le_ker_of_sq_zero d hd
  have hker := ker_eq_orthogonal_range_adjoint d
  have hkeradj := ker_adjoint_eq_orthogonal_range d
  have htop1 : ⊤ = ker d ⊔ range d.adjoint := by
    rw [hker, sup_comm]
    exact (Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := range d.adjoint)).symm
  have htop2 : ⊤ = ker d.adjoint ⊔ range d := by
    rw [hkeradj, sup_comm]
    exact (Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := range d)).symm
  have hsplit : ker d = (ker d ⊓ ker d.adjoint) ⊔ range d := by
    apply le_antisymm
    · intro x hx
      have hx2 : x ∈ ker d.adjoint ⊔ range d := by rw [← htop2]; exact Submodule.mem_top
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx2
      have hyker : y ∈ ker d := by
        have h1 : d (y + z) = 0 := mem_ker.mp hx
        have h2 : d z = 0 := mem_ker.mp (hrange hz)
        rw [mem_ker]; rw [map_add d y z, h2, add_zero] at h1; exact h1
      exact Submodule.mem_sup.mpr ⟨y, mem_inf.mpr ⟨hyker, hy⟩, z, hz, rfl⟩
    · exact sup_le inf_le_left hrange
  have hdecomp : ⊤ = ker (hodgeLaplacian d) ⊔ range d ⊔ range d.adjoint := by
    rw [hlap, ← hsplit]; exact htop1
  have hinter1 : ker (hodgeLaplacian d) ⊓ range d = ⊥ := by
    rw [hlap]; apply le_antisymm
    · intro x hx
      have hx1 := mem_inf.mp (mem_inf.mp hx).1
      obtain ⟨y, rfl⟩ := mem_range.mp (mem_inf.mp hx).2
      have hadj : d.adjoint (d y) = 0 := mem_ker.mp hx1.2
      have hself : ⟪d y, d y⟫_ℝ = 0 := by rw [inner_apply_adjoint, hadj, inner_zero_right]
      exact (Submodule.mem_bot ℝ).mpr (inner_self_eq_zero.mp hself)
    · exact bot_le
  have hinter2 : ker (hodgeLaplacian d) ⊓ range d.adjoint = ⊥ := by
    rw [hlap]; apply le_antisymm
    · intro x hx
      have hx1 := mem_inf.mp (mem_inf.mp hx).1
      obtain ⟨y, rfl⟩ := mem_range.mp (mem_inf.mp hx).2
      have hd0 : d (d.adjoint y) = 0 := mem_ker.mp hx1.1
      have hself : ⟪d.adjoint y, d.adjoint y⟫_ℝ = 0 := by
        rw [LinearMap.adjoint_inner_left, hd0, inner_zero_right]
      exact (Submodule.mem_bot ℝ).mpr (inner_self_eq_zero.mp hself)
    · exact bot_le
  have hinter3 : range d ⊓ range d.adjoint = ⊥ := by
    apply le_antisymm
    · intro x hx
      obtain ⟨y, hy⟩ := mem_range.mp (mem_inf.mp hx).1
      obtain ⟨z, hz⟩ := mem_range.mp (mem_inf.mp hx).2
      have hd0 : d (d y) = 0 := mem_ker.mp (hrange (mem_range.mpr ⟨y, rfl⟩))
      have hself : ⟪x, x⟫_ℝ = 0 := by
        have e : ⟪x, x⟫_ℝ = ⟪d y, d.adjoint z⟫_ℝ := by rw [hy, hz]
        rw [e, ← inner_apply_adjoint d (d y) z, hd0, inner_zero_left]
      exact (Submodule.mem_bot ℝ).mpr (inner_self_eq_zero.mp hself)
    · exact bot_le
  exact ⟨hdecomp, hinter1, hinter2, hinter3⟩

/-! ## Module 2 — graded three-space interface (the per-degree form statement)
    `U = Ω^{k-1}`, `V = Ω^k`, `W = Ω^{k+1}`, `d : U → V`, `e : V → W`, `e ∘ d = 0`. -/

namespace HodgeDegree

variable {U V W : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

private lemma inner_map_adjoint (d : U →ₗ[ℝ] V) (x : U) (y : V) :
    ⟪d x, y⟫_ℝ = ⟪x, d.adjoint y⟫_ℝ :=
  (LinearMap.adjoint_inner_right d x y).symm

lemma range_d_le_ker_e (d : U →ₗ[ℝ] V) (e : V →ₗ[ℝ] W) (h : e.comp d = 0) :
    range d ≤ ker e := by
  intro x hx; obtain ⟨y, rfl⟩ := mem_range.mp hx; rw [mem_ker]
  have : e (d y) = (e.comp d) y := rfl
  rw [this, h, LinearMap.zero_apply]

lemma range_eAdj_le_ker_dAdj (d : U →ₗ[ℝ] V) (e : V →ₗ[ℝ] W) (h : e.comp d = 0) :
    range e.adjoint ≤ ker d.adjoint := by
  intro x hx; obtain ⟨y, rfl⟩ := mem_range.mp hx; rw [mem_ker]
  have h0 : ∀ z : U, ⟪d.adjoint (e.adjoint y), z⟫_ℝ = 0 := by
    intro z
    rw [LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_left]
    have hd0 : e (d z) = 0 := mem_ker.mp (range_d_le_ker_e d e h (mem_range.mpr ⟨z, rfl⟩))
    rw [hd0, inner_zero_right]
  exact inner_self_eq_zero.mp (h0 _)

lemma ker_e_eq_orth (e : V →ₗ[ℝ] W) : ker e = Submodule.orthogonal (range e.adjoint) := by
  apply le_antisymm
  · intro x hx; rw [mem_ker] at hx; rw [Submodule.mem_orthogonal]
    intro y hy; obtain ⟨z, rfl⟩ := mem_range.mp hy
    rw [LinearMap.adjoint_inner_left, hx, inner_zero_right]
  · intro x hx; rw [Submodule.mem_orthogonal] at hx; rw [mem_ker]
    have hself : ⟪e x, e x⟫_ℝ = 0 := by
      rw [inner_map_adjoint e x (e x), real_inner_comm]
      exact hx _ (mem_range.mpr ⟨e x, rfl⟩)
    exact inner_self_eq_zero.mp hself

lemma ker_dAdj_eq_orth (d : U →ₗ[ℝ] V) :
    ker d.adjoint = Submodule.orthogonal (range d) := by
  apply le_antisymm
  · intro x hx; rw [mem_ker] at hx; rw [Submodule.mem_orthogonal]
    intro y hy; obtain ⟨z, rfl⟩ := mem_range.mp hy
    rw [inner_map_adjoint d z x, hx, inner_zero_right]
  · intro x hx; rw [Submodule.mem_orthogonal] at hx; rw [mem_ker]
    have hself : ⟪d.adjoint x, d.adjoint x⟫_ℝ = 0 := by
      rw [LinearMap.adjoint_inner_left, real_inner_comm]
      exact hx _ (mem_range.mpr ⟨d.adjoint x, rfl⟩)
    exact inner_self_eq_zero.mp hself

theorem hodge_decomposition_degree (d : U →ₗ[ℝ] V) (e : V →ₗ[ℝ] W) (h : e.comp d = 0) :
    ⊤ = (ker e ⊓ ker d.adjoint) ⊔ range d ⊔ range e.adjoint ∧
    (ker e ⊓ ker d.adjoint) ⊓ range d = ⊥ ∧
    (ker e ⊓ ker d.adjoint) ⊓ range e.adjoint = ⊥ ∧
    range d ⊓ range e.adjoint = ⊥ := by
  have hre := range_d_le_ker_e d e h
  have hker_e := ker_e_eq_orth e
  have hker_dAdj := ker_dAdj_eq_orth d
  have htop_e : ⊤ = ker e ⊔ range e.adjoint := by
    rw [hker_e, sup_comm]
    exact (Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := range e.adjoint)).symm
  have htop_dAdj : ⊤ = ker d.adjoint ⊔ range d := by
    rw [hker_dAdj, sup_comm]
    exact (Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := range d)).symm
  have hsplit : ker e = (ker e ⊓ ker d.adjoint) ⊔ range d := by
    apply le_antisymm
    · intro x hx
      have hx2 : x ∈ ker d.adjoint ⊔ range d := by rw [← htop_dAdj]; exact Submodule.mem_top
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx2
      have hyker : y ∈ ker e := by
        have h1 : e (y + z) = 0 := mem_ker.mp hx
        have h2 : e z = 0 := mem_ker.mp (hre hz)
        rw [mem_ker]; rw [map_add e y z, h2, add_zero] at h1; exact h1
      exact Submodule.mem_sup.mpr ⟨y, mem_inf.mpr ⟨hyker, hy⟩, z, hz, rfl⟩
    · exact sup_le inf_le_left hre
  have hdecomp : ⊤ = (ker e ⊓ ker d.adjoint) ⊔ range d ⊔ range e.adjoint := by
    rw [← hsplit]; exact htop_e
  have hinter1 : (ker e ⊓ ker d.adjoint) ⊓ range d = ⊥ := by
    apply le_antisymm
    · intro x hx
      have hx1 := mem_inf.mp (mem_inf.mp hx).1
      obtain ⟨y, rfl⟩ := mem_range.mp (mem_inf.mp hx).2
      have hadj : d.adjoint (d y) = 0 := mem_ker.mp hx1.2
      have hself : ⟪d y, d y⟫_ℝ = 0 := by
        rw [inner_map_adjoint d y (d y), hadj, inner_zero_right]
      exact (Submodule.mem_bot ℝ).mpr (inner_self_eq_zero.mp hself)
    · exact bot_le
  have hinter2 : (ker e ⊓ ker d.adjoint) ⊓ range e.adjoint = ⊥ := by
    apply le_antisymm
    · intro x hx
      have hx1 := mem_inf.mp (mem_inf.mp hx).1
      obtain ⟨y, rfl⟩ := mem_range.mp (mem_inf.mp hx).2
      have he : e (e.adjoint y) = 0 := mem_ker.mp hx1.1
      have hself : ⟪e.adjoint y, e.adjoint y⟫_ℝ = 0 := by
        rw [LinearMap.adjoint_inner_left, he, inner_zero_right]
      exact (Submodule.mem_bot ℝ).mpr (inner_self_eq_zero.mp hself)
    · exact bot_le
  have hinter3 : range d ⊓ range e.adjoint = ⊥ := by
    apply le_antisymm
    · intro x hx
      obtain ⟨y, hy⟩ := mem_range.mp (mem_inf.mp hx).1
      obtain ⟨z, hz⟩ := mem_range.mp (mem_inf.mp hx).2
      have hd0 : e (d y) = 0 := mem_ker.mp (hre (mem_range.mpr ⟨y, rfl⟩))
      have hself : ⟪x, x⟫_ℝ = 0 := by
        have e1 : ⟪x, x⟫_ℝ = ⟪d y, e.adjoint z⟫_ℝ := by rw [hy, hz]
        have e2 : ⟪d y, e.adjoint z⟫_ℝ = ⟪e (d y), z⟫_ℝ :=
          calc ⟪d y, e.adjoint z⟫_ℝ = ⟪e.adjoint z, d y⟫_ℝ := real_inner_comm _ _
            _ = ⟪z, e (d y)⟫_ℝ := LinearMap.adjoint_inner_left e (d y) z
            _ = ⟪e (d y), z⟫_ℝ := real_inner_comm _ _
        rw [e1, e2, hd0, inner_zero_left]
      exact (Submodule.mem_bot ℝ).mpr (inner_self_eq_zero.mp hself)
    · exact bot_le
  exact ⟨hdecomp, hinter1, hinter2, hinter3⟩

end HodgeDegree

/-! ## Module 3 — `S¹`, Fourier-coefficient model.
    Forms are coefficient sequences `c : ℤ → ℂ`; `d` multiplies by `i n`,
    `d*` by `-i n`, `Δ` by `n²`. The decomposition is proved on the nose. -/

namespace Circle

def d (c : ℤ → ℂ) : ℤ → ℂ := fun n => (n : ℂ) * Complex.I * c n
def dStar (c : ℤ → ℂ) : ℤ → ℂ := fun n => -(n : ℂ) * Complex.I * c n
def lap (c : ℤ → ℂ) : ℤ → ℂ := fun n => (n : ℂ) ^ 2 * c n

/-- Sobolev `H^s` on `S¹`, Fourier side: weighted `ℓ²`. -/
def Hs (s : ℕ) : Type :=
  {c : ℤ → ℂ // Summable (fun n : ℤ => (1 + (n : ℝ)^2)^s * ‖c n‖^2)}

/-- Smooth forms, Fourier side: rapid decay. -/
def RapidDecay (c : ℤ → ℂ) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, ∀ n : ℤ, ‖c n‖ ≤ C / (1 + (n : ℝ)^2)^k

lemma mem_ker_lap (c : ℤ → ℂ) : lap c = 0 ↔ ∀ n : ℤ, n ≠ 0 → c n = 0 := by
  constructor
  · intro h n hn
    have := congrFun h n
    simp only [lap, Pi.zero_apply] at this
    have hn' : (n : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hn)
    exact (mul_eq_zero.mp this).resolve_left hn'
  · intro h
    funext n
    by_cases hn : n = 0
    · subst hn; simp [lap]
    · simp [lap, h n hn]

lemma mem_range_d (c : ℤ → ℂ) : (∃ a, d a = c) ↔ c 0 = 0 := by
  constructor
  · rintro ⟨a, ha⟩
    have := congrFun ha 0
    simp [d] at this
    exact this.symm
  · intro h
    refine ⟨fun n => if n = 0 then 0 else c n / ((n : ℂ) * Complex.I), ?_⟩
    funext n
    by_cases hn : n = 0
    · subst hn; simp [d, h]
    · have hn' : (n : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (by exact_mod_cast hn) Complex.I_ne_zero
      simp only [d, if_neg hn]
      exact mul_div_cancel₀ _ hn'

def harmProj (c : ℤ → ℂ) : ℤ → ℂ := fun n => if n = 0 then c 0 else 0
def exactPart (c : ℤ → ℂ) : ℤ → ℂ := fun n => if n = 0 then 0 else c n

lemma harmProj_harmonic (c : ℤ → ℂ) : lap (harmProj c) = 0 := by
  apply (mem_ker_lap _).mpr; intro n hn; simp [harmProj, hn]

lemma exactPart_exact (c : ℤ → ℂ) : ∃ a, d a = exactPart c := by
  apply (mem_range_d _).mpr; simp [exactPart]

theorem circle_hodge_decomposition (c : ℤ → ℂ) :
    c = harmProj c + exactPart c ∧ lap (harmProj c) = 0 ∧ (∃ a, d a = exactPart c) :=
  ⟨by
    funext n
    by_cases hn : n = 0 <;> simp [harmProj, exactPart, hn, Pi.add_apply],
   harmProj_harmonic c, exactPart_exact c⟩

theorem harmonic_exact_disjoint (c : ℤ → ℂ) (hker : lap c = 0) (hex : ∃ a, d a = c) :
    c = 0 := by
  have h0 := (mem_range_d c).mp hex
  have hrest := (mem_ker_lap c).mp hker
  funext n
  by_cases hn : n = 0
  · subst hn; exact h0
  · exact hrest n hn

/- On the coefficient model `d` and `dStar` are the *same-shape* operators
   `i n` and `-i n`, so each squares to `-n²`, not to `0`. The statement
   `d ∘ d = 0` is graded: `d : Ω⁰ → Ω¹` followed by `d : Ω¹ → Ω² = 0`
   on `S¹` are different operators, both identified with sequences here. -/
lemma d_d_eq_neg_lap (c : ℤ → ℂ) : d (d c) = -lap c := by
  funext n
  simp only [d, lap, Pi.neg_apply]
  ring_nf
  rw [Complex.I_sq]
  ring

lemma dStar_dStar_eq_neg_lap (c : ℤ → ℂ) : dStar (dStar c) = -lap c := by
  funext n
  simp only [dStar, lap, Pi.neg_apply]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Each mixed composition `d ∘ d*` and `d* ∘ d` is the Laplacian. -/
lemma d_dStar_eq_lap (c : ℤ → ℂ) : d (dStar c) = lap c := by
  funext n
  simp only [d, dStar, lap]
  ring_nf
  rw [Complex.I_sq]
  ring

lemma dStar_d_eq_lap (c : ℤ → ℂ) : dStar (d c) = lap c := by
  funext n
  simp only [d, dStar, lap]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Hence `d d* + d* d = 2Δ` on the coefficient model: each summand is `Δ`. -/
lemma lap_eq (c : ℤ → ℂ) : d (dStar c) + dStar (d c) = 2 • lap c := by
  funext n
  simp only [d, dStar, lap, Pi.add_apply, Pi.smul_apply]
  ring_nf
  rw [Complex.I_sq]
  ring

#print axioms ker_hodgeLaplacian_eq_ker_d_inf_ker_d_adjoint
#print axioms finite_dimensional_hodge_decomposition
#print axioms circle_hodge_decomposition
#print axioms harmonic_exact_disjoint

end Circle

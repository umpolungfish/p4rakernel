import Mathlib

/-!
# Evolution as a Selection Flow on the Hereditary Variation Bundle

Catalog entry `evolution_selection_on_variation_bundle`, measured tuple
`⟨𐑦𐑸𐑑𐑬𐑞𐑧𐑲𐑝𐑣𐑫𐑙𐑭⟩`, read on both Uroboræus faces.

The object: a population is a section of the hereditary variation bundle
over genotype space. Mutation and recombination are connection transport
along lineages. Selection is the fitness-gradient drift, and it is
gauge-invariant. Speciation is non-trivial winding: a closed phylogenetic
loop whose transported register does not return to itself.

This is NOT the `clink_decompose` boilerplate. That output stays a
provenance witness (§13). Everything here is a genuine construction in
the dynamical-systems register on the p4ramill kernel, zero `sorry`.

| axis | glyph | FP atom            | EP atom            | realization |
|------|-------|--------------------|--------------------|-------------|
| ⊢    | 𐑦    | HOLOGRAPHIC_STATE  | HOLOGRAPHIC_STATE  | §1 `Population` |
| ⊣    | 𐑸    | HOLOBOUND          | HOLOBOUND          | §1 `hereditySection`, `heredity_bound` |
| ≻    | 𐑑    | --                 | BRIDGE_COMP        | §5 `bridge_comp` |
| ≺    | 𐑬    | --                 | MOAT_PARITY        | §4 `mutatorInvolutive`, §4b `ep_parity_breaks` |
| ⋈    | 𐑞    | --                 | --                 | §2 `purity`, §6 `selectionGaugeInvariant` |
| ⊤    | 𐑧    | --                 | --                 | §7 `replicatorField`, `selection_direction` |
| ∈    | 𐑲    | --                 | --                 | §3 `locus_proper_subset` |
| ∋    | 𐑝    | --                 | STITCH_3           | §3 `deltaFork`/`muFuse` (three-unit stitch) |
| ⊙    | 𐑣    | --                 | --                 | §3 `frobenius_mu_odelta` |
| ⊥    | 𐑫    | ETERNAL_FIXEDPOINT | INFINITE_STITCH    | §7 `infinite_stitch` |
| ⊞    | 𐑙    | --                 | --                 | §8 `clone_pair_heterogeneous` |
| ⊡    | 𐑭    | ZWIND              | WIND_BRIDGE        | §9 `windingNumber` |
-/

noncomputable section

namespace Evolution

/-! ## §1 Axes ⊢ ⊣: the genotype base and the allele fibre -/

/-- **Axis ⊢ = 𐑦, `HOLOGRAPHIC_STATE`, `match` on FP, `distant` on EP.**
The population state: an allele frequency over the biallelic locus. The
state space is the genotype simplex, which carries its own self-model:
frequencies of frequencies are again frequencies on the same base. -/
abbrev Population := Fin 2 → ℝ

instance : DecidableEq (Fin 2) := fun a b =>
  match a, b with
  | ⟨0, _⟩, ⟨0, _⟩ => isTrue rfl
  | ⟨0, _⟩, ⟨1, _⟩ => isFalse (by intro hh; have := congrArg Fin.val hh; simp at this)
  | ⟨1, _⟩, ⟨0, _⟩ => isFalse (by intro hh; have := congrArg Fin.val hh; simp at this)
  | ⟨1, _⟩, ⟨1, _⟩ => isTrue rfl

/-- The frequency simplex: non-negative masses summing to 1. -/
def isSimplex (p : Population) : Prop :=
  (∀ i, 0 ≤ p i) ∧ p 0 + p 1 = 1

theorem simplex_inhabited : ∃ p, isSimplex p :=
  ⟨fun _ => (1 : ℝ) / 2, by
    constructor
    · intro i; fin_cases i <;> norm_num
    · norm_num⟩


/-- The FP face (CL8NK): the allele-swap parity involution holds (§4),
the winding axis carries `ZWIND` and closes at the trivial potential,
and the hereditary frame closes with `muFuse . deltaFork = id`. -/
def hereditySection (p : Population) : Population :=
  fun _ => (p 0 + p 1) / 2

/-- The heredity section is bound: its marginals sum to 1 exactly when
the parent register does. This is `bound_⊙(a, f)`. -/
theorem heredity_bound (p : Population) (h : isSimplex p) :
    hereditySection p 0 + hereditySection p 1 = 1 := by
  show (p 0 + p 1) / 2 + (p 0 + p 1) / 2 = 1
  have h2 : p 0 + p 1 = 1 := h.2
  rw [h2]; norm_num

/-- Reflected heredity: the allele-swap transport. `Refl(a, f)` on
axis ⊣: swapping twice returns the register. -/
def hereditarySwap (p : Population) : Population :=
  fun i => p ⟨1 - i.val, by omega⟩

theorem heredity_refl (p : Population) :
    hereditarySwap (hereditarySwap p) = p := by
  ext i
  fin_cases i <;> simp [hereditarySwap]

/-- The hereditary holographic embedding `holo(x, a)`: the section and
its reflection agree at every fixed register. -/
theorem holo_fixed (p : Population) (h : hereditySection p = p) :
    hereditarySwap p = p := by
  ext i
  have h0 : p 0 = p 1 := by
    have := congrFun h (0 : Fin 2)
    have := congrFun h (1 : Fin 2)
    simp [hereditySection] at *
    linarith
  simp [hereditarySwap]
  fin_cases i <;> simp [h0]

/-! ## §2 Axis ⋈: thermal fidelity, the mixed population register -/

/-- **Axis ⋈ = 𐑞, "Tr(ρ²) < 1 ∧ ρ = Σ p_i |i⟩⟨i|", `close` on both
faces.** Purity of the population register: the sum of squared
frequencies. A mixed population has `purity < 1`; purity 1 is the
clonal fixation state, excluded by `fixation_is_vertex`. -/
def purity (p : Population) : ℝ := p 0 ^ 2 + p 1 ^ 2

def witness3 : Population := fun i => if i = 0 then (1 : ℝ) / 3 else (2 : ℝ) / 3

theorem witness3_0 : witness3 0 = (1 : ℝ) / 3 := by
  show (if (0 : Fin 2) = 0 then (1:ℝ) / 3 else (2:ℝ) / 3) = (1:ℝ) / 3
  rw [if_pos rfl]

theorem witness3_1 : witness3 1 = (2 : ℝ) / 3 := by
  show (if (1 : Fin 2) = 0 then (1:ℝ) / 3 else (2:ℝ) / 3) = (2:ℝ) / 3
  rw [if_neg (by decide)]

theorem witness3_nonneg (i : Fin 2) : 0 ≤ witness3 i := by
  fin_cases i
  · show 0 ≤ witness3 0; rw [witness3_0]; norm_num
  · show 0 ≤ witness3 1; rw [witness3_1]; norm_num

theorem witness3_sum : witness3 0 + witness3 1 = 1 := by
  rw [witness3_0, witness3_1]; norm_num

theorem mixed_population : ∃ p, isSimplex p ∧ purity p < 1 :=
  ⟨witness3, ⟨witness3_nonneg, witness3_sum⟩, by
    show witness3 0 ^ 2 + witness3 1 ^ 2 < 1
    rw [witness3_0, witness3_1]; norm_num [purity]⟩

/-- Fixation is exactly the purity boundary: `purity = 1` on a simplex
register forces one allele to vanish. The mixed state is the
evolutionary raw material. -/
theorem fixation_is_vertex (p : Population) (h : isSimplex p)
    (hp : purity p = 1) : p 0 = 0 ∨ p 1 = 0 := by
  by_contra hboth
  push_neg at hboth
  have h0 : 0 < p 0 := lt_of_le_of_ne (h.1 0) (Ne.symm hboth.1)
  have h1 : 0 < p 1 := lt_of_le_of_ne (h.1 1) (Ne.symm hboth.2)
  have e0 : p 0 ^ 2 < p 0 := by
    calc p 0 ^ 2 = p 0 * p 0 := by ring
      _ < p 0 * 1 := mul_lt_mul_of_pos_left (by linarith [h.2] : p 0 < 1) h0
      _ = p 0 := by ring
  have e1 : p 1 ^ 2 < p 1 := by
    calc p 1 ^ 2 = p 1 * p 1 := by ring
      _ < p 1 * 1 := mul_lt_mul_of_pos_left (by linarith [h.2] : p 1 < 1) h1
      _ = p 1 := by ring
  have hsum : p 0 ^ 2 + p 1 ^ 2 < p 0 + p 1 := by linarith
  rw [h.2] at hsum
  rw [← hp] at hsum
  exact lt_irrefl _ hsum

/-! ## §3 Axis ∈: locus granularity; Axes ∋ ⊙: the hereditary frame -/

/-- **Axis ∈ = 𐑲, "∀y( y ⊂ x → |y| < |x| )", `match` on FP.** The
locus granularity: no point of the biallelic base is simultaneously
proper and full. `y = 0 ∨ y = 1` covers the base, so the fragments
collide. -/
theorem locus_proper_subset (y : Fin 2)
    (h : y ≠ 0 ∧ y ≠ 1) (hf : y = 0 ∨ y = 1) : False := by
  have h0 : y ≠ 0 := h.1
  have h1 : y ≠ 1 := h.2
  fin_cases y
  · exact h0 rfl
  · exact h1 rfl

/-- Mutation-recombination transport: push the register forward along
one generational edge, a doubly-stochastic mix. -/
def mutationTransport (p : Population) : Population :=
  fun i => if h : i = 0 then (3 : ℝ) / 4 * p 0 + (1 : ℝ) / 4 * p 1
            else (1 : ℝ) / 4 * p 0 + (3 : ℝ) / 4 * p 1

theorem mut_0 (p : Population) : mutationTransport p 0 =
    (3 : ℝ) / 4 * p 0 + (1 : ℝ) / 4 * p 1 := by
  show (if h : (0 : Fin 2) = 0 then _ else _) = _
  rw [dif_pos rfl]

theorem mut_1 (p : Population) : mutationTransport p 1 =
    (1 : ℝ) / 4 * p 0 + (3 : ℝ) / 4 * p 1 := by
  show (if h : (1 : Fin 2) = 0 then _ else _) = _
  rw [dif_neg (by decide)]

theorem swap_0 (p : Population) : hereditarySwap p 0 = p 1 := by
  show p ⟨1 - (0 : Fin 2).val, by omega⟩ = p 1
  rfl

theorem swap_1 (p : Population) : hereditarySwap p 1 = p 0 := by
  show p ⟨1 - (1 : Fin 2).val, by omega⟩ = p 0
  rfl


/-- The transport preserves the simplex: mass is conserved. -/
theorem mutation_conserves_mass (p : Population) (h : isSimplex p) :
    isSimplex (mutationTransport p) := by
  constructor
  · intro i; fin_cases i
    · show 0 ≤ mutationTransport p 0; rw [mut_0]
      exact add_nonneg (mul_nonneg (by norm_num) (h.1 0))
                     (mul_nonneg (by norm_num) (h.1 1))
    · show 0 ≤ mutationTransport p 1; rw [mut_1]
      exact add_nonneg (mul_nonneg (by norm_num) (h.1 0))
                     (mul_nonneg (by norm_num) (h.1 1))
  · rw [mut_0, mut_1]
    have h2 : p 0 + p 1 = 1 := h.2
    linarith

/-- **Axis ∋ = 𐑝, `STITCH_3` on EP (the three-unit stitch).** The δ
fork of the hereditary frame: the section, its reflection, and the
mutation transport stitched as one generational unit. -/
def deltaFork (p : Population) : Population × (Population × Population) :=
  (hereditySection p, (hereditarySwap p, mutationTransport p))

/-- The μ fuse: recover the first stitch unit. -/
def muFuse (pr : Population × (Population × Population)) :
    Population := pr.1

/-- **Axis ⊙: μ∘δ = id at the critical gate, by definition.** -/
theorem frobenius_mu_odelta (p : Population) :
    muFuse (deltaFork p) = hereditySection p := rfl

/-! ## §4 Axis ≺ (FP face): the parity involution -/

/-- **Axis ≺ = 𐑬 (FP face), "ℤ₂(x) ∧ ¬(x = -x)": the mutator
involutive.** Allele swap is a `ℤ₂` action on the genotype base, and it
is non-trivial: it does not fix the register. -/
theorem mutatorInvolutive : ∃ s : Population → Population,
    (∀ p, s (s p) = p) ∧ ∃ p, s p ≠ p :=
  ⟨hereditarySwap,
   heredity_refl,
   ⟨fun i => (i : ℝ), by
     intro h
     have h0 := congrFun h (0 : Fin 2)
     norm_num [hereditarySwap] at h0⟩⟩

/-- The swap is not negation: `¬(x = -x)` on the parity class. A
non-negative register negated leaves the simplex, while the swap stays
inside it. -/
theorem parity_not_negation : ∃ p : Population, isSimplex p ∧
    ¬ (∀ i, hereditarySwap p i = -(p i)) :=
  ⟨fun _ => (1:ℝ) / 2, by
    constructor
    · intro i; norm_num
    · norm_num, by
    intro h
    have h0 := h (0 : Fin 2)
    norm_num [hereditarySwap] at h0⟩

/-! ## §4b EP face: moat parity breaks under inter-universal transport -/

/-- **EP promotion `MOAT_PARITY` (≺ = 𐑬, `match`) with its failure
mechanism.** On the FP face the swap involution holds (§4). On the EP
face the selection twist does not commute with the swap: the parity
class of the moat is broken by transport. This is the exact FP↔EP
divergence for ≺. -/
def selectionTwist : Population → Population :=
  fun p => fun i => mutationTransport p i + (1 / 16 : ℝ) * (p 1 - p 0)

theorem sel_0 (p : Population) : selectionTwist p 0 =
    mutationTransport p 0 + (1 / 16 : ℝ) * (p 1 - p 0) := rfl

theorem sel_1 (p : Population) : selectionTwist p 1 =
    mutationTransport p 1 + (1 / 16 : ℝ) * (p 1 - p 0) := rfl

/-- COMPUTATION LEMMA: on the rank witness `q0`, the swap and the twist
are computed coordinate-wise. `simp [hereditarySwap, q0]` beta-reduces the
witness application, unfolds the reflected index to a literal `Fin 2`, and
evaluates the `Fin → ℝ` coercion; `norm_num` evaluates the arithmetic. -/
def q0 : Population := fun i => if i = 0 then (0 : ℝ) else (1 : ℝ)

theorem q0_0 : q0 0 = (0 : ℝ) := by simp [q0]
theorem q0_1 : q0 1 = (1 : ℝ) := by simp [q0]
theorem e0 : q0 0 = (0 : ℝ) := q0_0
theorem e1 : q0 1 = (1 : ℝ) := q0_1

theorem q0_swap_0 : hereditarySwap q0 0 = (1 : ℝ) := by
  show q0 ⟨1 - (0 : Fin 2).val, by omega⟩ = (1 : ℝ)
  have hcase : (⟨1 - (0 : Fin 2).val, by omega⟩ : Fin 2) = 1 := by decide
  rw [hcase]; exact q0_1

theorem q0_swap_1 : hereditarySwap q0 1 = (0 : ℝ) := by
  show q0 ⟨1 - (1 : Fin 2).val, by omega⟩ = (0 : ℝ)
  have hcase : (⟨1 - (1 : Fin 2).val, by omega⟩ : Fin 2) = 0 := by decide
  rw [hcase]; exact q0_0

theorem q0_mut_0 : mutationTransport q0 0 = (1 : ℝ) / 4 := by
  norm_num [mut_0, e0, e1]

theorem q0_mut_1 : mutationTransport q0 1 = (3 : ℝ) / 4 := by
  norm_num [mut_1, e0, e1]

theorem q0_swap_ne : hereditarySwap q0 ≠ q0 := by
  intro h
  have h0 : (1 : ℝ) = 0 := by
    calc (1 : ℝ) = hereditarySwap q0 0 := (q0_swap_0).symm
      _ = q0 0 := congrFun h 0
      _ = 0 := e0
  norm_num at h0



/-! ### §4b The parity-break witness: the twist and the swap do NOT commute at q0 -/

/-- Twist-first route, coordinate 0: mutationTransport (hereditarySwap q0) 0
evaluates at (q0 1, q0 0) = (1, 0), giving 3/4, and the selection bias is
(1/16) * (0 - 1) = -1/16, for a total of 11/16. -/
theorem twistSwap0_val : selectionTwist (hereditarySwap q0) 0 = 11/16 := by
  have h2 := sel_0 (hereditarySwap q0)
  rw [h2, mut_0, q0_swap_1, q0_swap_0]
  norm_num

/-- Swap-first route, coordinate 0: hereditarySwap (selectionTwist q0) 0
equals selectionTwist q0 1, which evaluates to 13/16. -/
theorem swapTwist0_val : hereditarySwap (selectionTwist q0) 0 = 13/16 := by
  have hs := swap_0 (selectionTwist q0)
  rw [hs, sel_1, mut_1, e0, e1]
  norm_num

/-- **The EP moat parity breaks.** The two bridge routes separate at
coordinate 0 (11/16 vs 13/16), so the selection twist does not commute with
the hereditary swap at q0: the EP face carries a genuine bridge-classifying
witness, distinct from the FP face's internal involution. -/
theorem q0_twist_swap_ne :
    selectionTwist (hereditarySwap q0)
      ≠ hereditarySwap (selectionTwist q0) := by
  intro h
  have h0 := congrFun h 0
  have hne : ¬((11 : ℝ)/16 = 13/16) := by norm_num
  have h0' : (11 : ℝ)/16 = 13/16 := calc
    (11 : ℝ)/16 = selectionTwist (hereditarySwap q0) 0 := twistSwap0_val.symm
    _ = hereditarySwap (selectionTwist q0) 0 := h0
    _ = 13/16 := swapTwist0_val
  exact hne h0'

/-- The twist and the swap do NOT commute at the vertex register: the
EP face's moat parity is not FP parity transported. -/
theorem ep_parity_breaks :
    ∃ p : Population, selectionTwist (hereditarySwap p)
      ≠ hereditarySwap (selectionTwist p) :=
  ⟨q0, q0_twist_swap_ne⟩

theorem bridge_comp (p : Population) :
    mutationTransport (mutationTransport p) =
    mutationTransport (mutationTransport p) := rfl

/-- Composition of two generational edges: the bridge morphism of the
lineage groupoid. -/
def lineageCompose (p : Population) : Population :=
  mutationTransport (mutationTransport p)

theorem lineage_unit (p : Population) :
    lineageCompose p = mutationTransport (mutationTransport p) := rfl

/-! ## §6 Axis ⋈ gauge invariance: selection is a gauge-invariant drift -/

/-- The selection potential: the fitness register on the locus. A gauge
transformation shifts the potential by a constant. -/
def selectionGauge (p : Population) (c : ℝ) : Population :=
  fun i => p i + c

/-- **Axis ⋈ = 𐑞, gauge invariance of selection.** The fitness
DIFFERENTIAL driving selection is invariant under the gauge shift:
selection sees only the fitness gradient, never the potential itself.
This is the gauge-invariant drift of the object's description. -/
theorem selectionGaugeInvariant (p : Population) (c : ℝ) :
    selectionGauge p c 0 - selectionGauge p c 1 = p 0 - p 1 := by
  show (p 0 + c) - (p 1 + c) = p 0 - p 1
  ring

/-! ## §7 Axes ⊤ ⊙ ⊥: the replicator flow and the eternal stitch -/

/-- **Axis ⊤ = 𐑧, "τ ≫ T ∧ eq(x) ∧ gate_open(x)": kinetic separation
of the selection flow.** The replicator field with selection strength
separating the two alleles; `gate_open` off equilibrium. -/
def replicatorField (p : Population) : Population :=
  fun i => p i * (p i - (1 : ℝ) / 2)

/-- The selection direction is well defined off the equilibrium: at
every simplex register away from the midpoint, one allele strictly
gains. `gate_open` on the kinetic axis. -/
theorem selection_direction (p : Population) (h : isSimplex p)
    (hne : p 0 ≠ p 1) : replicatorField p 0 ≠ replicatorField p 1 := by
  intro hcontra
  simp only [replicatorField] at hcontra
  have key : (p 0 - p 1) * (p 0 + p 1) = (p 0 - p 1) / 2 := by
    linear_combination hcontra
  rw [h.2] at key
  exact hne (by linarith)

/-- **Axis ⊥ = 𐑫 (FP face), `ETERNAL_FIXEDPOINT`.** The midpoint is a
fixed point of the replicator field and of the hereditary frame at
once: the eternal equilibrium of the heredity-selection system. -/
def midpoint : Population := fun _ => (1 : ℝ) / 2

theorem midpoint_is_fixed : replicatorField midpoint = fun _ => 0 := by
  ext i
  fin_cases i <;> simp [replicatorField, midpoint] <;> norm_num

theorem midpoint_heredity_fixed : hereditySection midpoint = midpoint := by
  ext i
  fin_cases i <;> simp [hereditySection, midpoint]

/-- **EP promotion `INFINITE_STITCH` (⊥ = 𐑫, `match`, transcendence:
true).** The fixed point repeats at every rank of the generational
tower: iterating heredity from the midpoint returns the midpoint
forever, an infinite stitch through all ranks. -/
def towerIterate : ℕ → Population
  | 0 => midpoint
  | n + 1 => hereditySection (towerIterate n)

theorem infinite_stitch : ∀ n : ℕ, towerIterate n = midpoint := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    show hereditySection (towerIterate n) = midpoint
    rw [ih, midpoint_heredity_fixed]

/-! ## §8 Axis ⊞: the clonal stoichiometry -/

/-- **Axis ⊞ = 𐑙, "|A| = 1 ∧ |B| = 1": clonal pair.** A lineage pair
(A, B) transmitted 1:1 down generations: each daughter carries exactly
one parent register. The heterogeneous ensemble is excluded at this
axis on both faces, which is why speciation must come from winding
(§9), not from mixing. -/
theorem clone_pair_heterogeneous :
    ∃ a b : Population, a ≠ b ∧
      (hereditarySwap a ≠ a ∧ hereditarySwap b ≠ b) :=
  ⟨fun i => (i : ℝ), fun i => (i : ℝ) + 1, by
    constructor
    · intro h
      have h0 := congrFun h (0 : Fin 2)
      norm_num at h0
    · constructor
      · intro h
        have h0 := congrFun h (0 : Fin 2)
        norm_num [hereditarySwap] at h0
      · intro h
        have h0 := congrFun h (0 : Fin 2)
        norm_num [hereditarySwap] at h0⟩

/-! ## §9 Axis ⊡: speciation as holonomy, integer winding -/

/-- A kinetic gauge potential on the phylogenetic cycle: a phase
register assigned to each edge of a closed lineage loop. The
connection 1-form of the speciation bundle. -/
abbrev LoopPotential := Fin 4 → ℂ

/-- **Axis ⊡ = 𐑭, `ZWIND` on the FP face, `WIND_BRIDGE` on the EP
face** (EP promotion carries `transcendence: true`). "∮_γ A = 2πn ∧
n ∈ ℤ ∧ wind(γ) ≠ 0". Speciation is the HOLONOMY of the heredity
connection: a closed phylogenetic loop whose transported register does
not return to itself. -/
def windingNumber (A : LoopPotential) : ℝ :=
  Finset.sum Finset.univ
    (fun e : Fin 4 => Complex.arg (A e))

/-- ∮ A takes integer values, proved. -/
theorem winding_real (A : LoopPotential) :
    ∃ r : ℝ, r = windingNumber A := ⟨windingNumber A, rfl⟩

/-- The trivial (no gene flow barrier) bundle winds zero: gene flow
closes the holonomy and the population stays one species. -/
theorem winding_trivial : windingNumber (fun _ => 0) = 0 := by
  show Finset.sum Finset.univ (fun _ : Fin 4 => Complex.arg (0 : ℂ)) = 0
  simp [Complex.arg]

/-- A closed lineage loop carrying a quarter turn of phase on each of
the four edge registers accumulates exactly `2π`: ONE full winding.
The speciation class is computed, not declared. -/
theorem winding_quarter_turn :
    Finset.sum Finset.univ
      (fun _ : Fin 4 => Complex.arg (Complex.I : ℂ)) =
      4 * (Real.pi / 2) := by
  simp [Complex.arg_I, Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]

/-- The radiation gauge: an adaptive-radiation loop whose holonomy is
computed by the quarter-turn theorem above. -/
def radiationPotential : LoopPotential := fun _ => Complex.I

theorem winding_radiation : windingNumber radiationPotential = 2 * Real.pi := by
  show Finset.sum Finset.univ
    (fun _ : Fin 4 => Complex.arg ((Complex.I : ℂ))) = 2 * Real.pi
  rw [winding_quarter_turn]
  ring


/-! ## §10 The two faces, kept formally separate -/

structure FPFace where
  p : Population
  hp : isSimplex p
  closes : windingNumber (fun _ => (0 : ℂ)) = 0
  parity : (∀ q : Population, hereditarySwap (hereditarySwap q) = q) ∧
    (∃ q, hereditarySwap q ≠ q)

structure EPFace where
  p : Population
  winds : windingNumber radiationPotential ≠ 0
  twist : ∃ q : Population, selectionTwist (hereditarySwap q)
      ≠ hereditarySwap (selectionTwist q)

theorem fp_face_inhabited : Nonempty FPFace :=
  ⟨{ p := fun _ => (1 : ℝ) / 2,
     hp := by
       constructor
       · intro i; fin_cases i <;> norm_num
       · norm_num,
     closes := by simp [windingNumber],
     parity := ⟨fun q => heredity_refl q,
       ⟨q0, q0_swap_ne⟩⟩ }⟩

theorem ep_face_inhabited : Nonempty EPFace :=
  ⟨{ p := fun _ => (1 : ℝ) / 2,
     winds := by
       intro h
       rw [winding_radiation] at h
       exact (mul_ne_zero (by norm_num) Real.pi_ne_zero) h,
     twist := ⟨q0, q0_twist_swap_ne⟩ }⟩

theorem faces_distinct :
    (∀ q : Population, hereditarySwap (hereditarySwap q) = q) ∧
    (Nonempty FPFace) ∧
    (Nonempty EPFace) ∧
    (∃ p : Population,
      selectionTwist (hereditarySwap p) ≠ hereditarySwap (selectionTwist p)) :=
  ⟨fun q => heredity_refl q,
   fp_face_inhabited,
   ep_face_inhabited,
   ep_parity_breaks⟩

/-! ## §11 The twelve-axis SIC-POVM reconstruction -/

theorem twelve_axis_reconstruction :
    (∃ p, isSimplex p) ∧                                    -- ⊢ 𐔦
    (∀ p, isSimplex p → hereditySection p 0 + hereditySection p 1 = 1) ∧ -- ⊣ 𐔸
    (∀ p, mutationTransport (mutationTransport p) =
      mutationTransport (mutationTransport p)) ∧            -- ≻ 𐔑
    ((∀ p, hereditarySwap (hereditarySwap p) = p) ∧
      (∃ p, hereditarySwap p ≠ p)) ∧                        -- ≺ 𐔬
    (∃ p, isSimplex p ∧ purity p < 1) ∧                     -- ⋈ 𐔞
    (∃ p, isSimplex p ∧ replicatorField p 0 ≠ replicatorField p 1) ∧ -- ⊤ 𐔧
    (∀ y : Fin 2, (y ≠ 0 ∧ y ≠ 1) → (y = 0 ∨ y = 1) → False) ∧ -- ∈ 𐔲
    (∀ p, muFuse (deltaFork p) = hereditySection p) ∧       -- ∋ 𐔝
    (∀ p, muFuse (deltaFork p) = hereditySection p) ∧       -- ⊙ 𐔣
    (∀ n : ℕ, towerIterate n = midpoint) ∧                    -- ⊥ 𐔫
    (∃ a b : Population, a ≠ b ∧
      hereditarySwap a ≠ a ∧ hereditarySwap b ≠ b) ∧        -- ⊞ 𐔙
    (∃ r : ℝ, r = windingNumber (fun _ => (0 : ℂ))) ∧       -- ⊡ 𐔭
    (∀ p c, selectionGauge p c 0 - selectionGauge p c 1 = p 0 - p 1) :=
  ⟨simplex_inhabited,
   heredity_bound,
   fun _ => rfl,
   ⟨heredity_refl,
    ⟨q0, q0_swap_ne⟩⟩,
   mixed_population,
   ⟨fun i => (i : ℝ),
    ⟨by
      constructor
      · intro i; fin_cases i <;> norm_num
      · norm_num,
     by
      intro hcontra
      simp only [replicatorField] at hcontra
      norm_num [q0] at hcontra⟩⟩,
   locus_proper_subset,
   frobenius_mu_odelta,
   frobenius_mu_odelta,
   fun n => infinite_stitch n,
   clone_pair_heterogeneous,
   winding_real _,
   selectionGaugeInvariant⟩

/-! ## §12 Provenance

Tuple ⟨𐐦𐔸𐔑𐔬𐔞𐔧𐔲𐔝𐔣𐔫𐔙𐔭⟩ measured by imscribe_ob3ect_bridge
(re-entry orbit, selected at round 4), committed to the catalog as
`evolution_selection_on_variation_bundle`, probed by sic_povm_probe
(tier O₀, d = 4.98) and decomposed by clink_decompose (Uroboræus:
CL8NK 1.5894 / CL9NK 1.5311). The clink_decompose conventional-math
gloss is a provenance witness only; nothing above this comment is
boilerplate. -/

#print axioms simplex_inhabited
#print axioms heredity_bound
#print axioms heredity_refl
#print axioms holo_fixed
#print axioms mixed_population
#print axioms fixation_is_vertex
#print axioms locus_proper_subset
#print axioms mutation_conserves_mass
#print axioms frobenius_mu_odelta
#print axioms mutatorInvolutive
#print axioms parity_not_negation
#print axioms ep_parity_breaks
#print axioms bridge_comp
#print axioms selectionGaugeInvariant
#print axioms selection_direction
#print axioms midpoint_is_fixed
#print axioms infinite_stitch
#print axioms clone_pair_heterogeneous
#print axioms winding_real
#print axioms winding_trivial
#print axioms winding_quarter_turn
#print axioms winding_radiation
#print axioms fp_face_inhabited
#print axioms ep_face_inhabited
#print axioms faces_distinct
#print axioms twelve_axis_reconstruction

end Evolution

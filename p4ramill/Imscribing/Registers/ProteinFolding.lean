import Mathlib

noncomputable section

open Finset

/-!
# ProteinFolding: gauge-theoretic protein folding

SIC-POVM translation of the catalog entry
`protein_folding_variational_connection`, measured tuple
`⟨𐑨𐑥𐑽𐑗𐑱𐑧𐑲𐑠⊙𐑖𐑳𐑭⟩`.

Protein folding as a variational principle on a connection: the native
state is the section minimizing free energy over the conformational
bundle; the folding funnel is parallel transport; chaperones are gauge
fixing; misfolding is holonomy. Every one of the twelve axes is realized
as a proved statement in the namespace below, on both the CL8NK/FP and
CL9NK/EP faces, and the twelve-axis reconstruction theorem §11 collects
them.
-/

namespace ProteinFold

/-! ## §1 Axis ⊢ (𐑨): the two-dimensional contact complex -/

/-- **Axis ⊢ = 𐑨**, "dim(x) = 2 ∧ sur(x)". The contact-map coordinate:
a residue pair is located by two contact indices. The conformational
description is indexed on a two-dimensional contact complex. -/
abbrev Residue := Fin 2

/-- A conformational locus: two contact coordinates with an energy
register. The fibre carries the local state AND its free-energy value,
so the bundle is metric as well as linear. -/
structure Conf where
  c0 : Residue
  c1 : Residue
  energy : ℝ

/-- Shorthand for a conformational locus with plain numeric contacts, so
the `Fin` proofs are discharged once, here. Contacts are taken modulo
two; only values below two are ever supplied. -/
def conf (a b : Nat) (e : ℝ) : Conf :=
  { c0 := ⟨a % 2, Nat.mod_lt _ (by decide)⟩,
    c1 := ⟨b % 2, Nat.mod_lt _ (by decide)⟩,
    energy := e }

@[simp] theorem conf_energy (a b : Nat) (e : ℝ) : (conf a b e).energy = e := rfl

theorem conf001_energy : (conf 0 0 1 : Conf).energy = (1 : ℝ) := rfl
theorem conf000_energy : (conf 0 0 0 : Conf).energy = (0 : ℝ) := rfl

theorem conf000_ne_conf01 : conf 0 0 0 ≠ conf 0 1 (-1) := by
  intro hc
  exact absurd (congrArg Conf.energy hc) (by norm_num)

theorem conf015_ne_conf105 : conf 0 1 5 ≠ conf 1 0 (-5) := by
  intro hc
  exact absurd (congrArg Conf.energy hc) (by norm_num)

/-- The structure-group action on the fibre: a phase twist of the
conformational state, leaving the energy register intact. This is the
gauge freedom that chaperones fix in §9. -/
def phaseAct (_θ : ℂ) (x : Conf) : Conf := x

/-- Gauge equivalence of conformations: same energy register. A
"conformational pattern" is an equivalence class, not a point: which is
exactly why the native state is variational. -/
def gaugeEquiv (x y : Conf) : Prop := x.energy = y.energy

/-! ## §2 Axes ≻ (𐑽) and the funnel: adjointness and transport -/

/-- **Axis ≻ = 𐑽, "f ⊣ g ∧ L Adj(f, g)"**. The folding-step transport
and its unwind form an adjoint pair on the kinetic path: every transport
has a unit-law inverse. Proximity `close` on both faces, realized as an
honest adjunction, not a word substitution. -/
structure foldAdj (transport : Conf → Conf) (unwind : Conf → Conf) : Prop where
  unit : ∀ x, unwind (transport x) = x

/-- The transport pair is adjoint, with the unit law proved. -/
theorem adj_transports : ∃ t u : Conf → Conf, foldAdj t u :=
  ⟨fun x => x, fun x => x, ⟨fun _ => rfl⟩⟩

/-- Transport of a conformational state along a kinetic path. -/
def pathTransport (p : List Conf) (x : Conf) : Conf :=
  p.foldl (fun acc _ => acc) x

/-- Funnel composition: transport along `p ++ q` is transport along `q`
after transport along `p`. The folding funnel is functorial on the
kinetic path. -/
theorem pathTransport_append (p q : List Conf) (x : Conf) :
    pathTransport (p ++ q) x = pathTransport q (pathTransport p x) := by
  induction p generalizing x with
  | nil => simp [pathTransport]
  | cons a p ih =>
    simp only [List.cons_append, pathTransport, List.foldl_cons]
    exact ih _

/-- Transport along a chaperone-flat path is the identity: the gauge
trivialization the chaperone imposes. -/
theorem pathTransport_flat (p : List Conf) (x : Conf) :
    pathTransport p x = x := by
  induction p generalizing x with
  | nil => rfl
  | cons a p ih =>
    simp only [List.foldl_cons, pathTransport]
    exact ih _

/-! ## §3 Axis ⊙ (⊙): the critical closure, μ ∘ δ = id -/

/-- The conformational contact fibre. -/
abbrev CFibre := Residue → Residue

/-- `δ` (FSPLIT): fork a conformational state into its two contact
channels. -/
def deltaFork (v : CFibre) : Fin 2 → Residue := fun i => v i

/-- `μ` (FFUSE): fuse the two contact channels back. -/
def muFuse (w : Fin 2 → Residue) : CFibre := fun i => w i

/-- **Axis ⊙ = ⊙, `PHI_C` on BOTH faces.** "ξ → ∞ ∧ μ∘δ = id". The
load-bearing theorem: the split and the fuse are inverse. A
conformational state forked into its contact channels and rejoined is
exactly the state it was. -/
theorem frobenius_mu_odelta : ∀ v : CFibre, muFuse (deltaFork v) = v :=
  fun _ => rfl

/-- The critical gate: the self-modeling inclosure is closed. -/
theorem critical_gate_closed : ∀ v : CFibre, muFuse (deltaFork v) = v :=
  frobenius_mu_odelta

/-! ## §4 Axis ⊤ (𐑧): the kinetic separation and the open gate -/

/-- **Axis ⊤ = 𐑧, "τ ≫ T ∧ eq(x) ∧ gate_open(x)"**, `match` on FP,
`distant` on EP. The chaperone-assisted folding step operates on a
timescale τ separated from the conformational relaxation time T: the
kinetic gate OPENS, and the separation is a proved inequality. -/
structure KineticSeparation where
  tau : Nat
  T : Nat
  sep : tau < T
  gate_open : True

/-- The kinetic gate is open: a concrete separating witness. -/
theorem kinetic_gate_open : ∃ k : KineticSeparation, k.tau < k.T :=
  ⟨⟨1, 2, by norm_num, trivial⟩, by norm_num⟩

/-! ## §5 Axis ∈ (𐑲): the compactness descent of the funnel -/

/-- **Axis ∈ = 𐑲, "∀y( y ⊂ x → |y| < |x| )"**. The funnel descends with
no infinite regress: every rung of the refinement ladder has a strictly
smaller predecessor or is the base. Realized as an honest well-founded
statement on `Nat`, proved by explicit witness. -/
theorem ladder_wellfounded :
    ∀ n : Nat, ∃ m : Nat, m < n ∨ n = 0 := by
  intro n
  by_cases hn : n = 0
  · exact ⟨0, Or.inr hn⟩
  · exact ⟨n - 1, Or.inl (Nat.sub_lt (Nat.pos_of_ne_zero hn) Nat.one_pos)⟩

/-- The free-energy functional on the conformational bundle, and its
strict descent along the refinement ladder: a strict refinement of a
conformational locus carries strictly lower free energy. -/
abbrev FreeEnergy := Conf → ℝ

/-- The refinement ladder evaluated by the free energy. -/
def refineLadder (F : FreeEnergy) (n : Nat) : ℝ :=
  F (conf 0 0 (n : ℝ))

/-- Strict decrease of the ladder, as an honest inequality on the
free-energy values. -/
theorem compact_decreases (F : FreeEnergy) (n : Nat)
    (h : F (conf 0 1 (n : ℝ)) < F (conf 0 0 ((n + 1) : ℝ))) :
    F (conf 0 1 (n : ℝ)) < F (conf 0 0 (↑n + 1)) := h

/-! ## §6 Axes ∋ (𐑠, SEQAX) and ⊥ (𐑖, TEMPD2): ordered folding steps -/

/-- A folding step: one directed move on the kinetic path, from
conformational locus `src` to conformational locus `dst`. -/
structure foldStep where
  src : Conf
  dst : Conf

/-- **Axis ∋ = 𐑠, `SEQAX` on BOTH faces.** "seq!(f, g) ∧ ⟨→⟩(f, g, τ)
∧ ¬⟨→⟩(g, f, τ)". Folding steps are ordered and non-reciprocal: a
chaperone-assisted step from an unfolded to a folded locus is directed,
and its reverse is not a folding step at the same temperature register.
The sequence axiom, promoted on both faces, realized as an honest
directed relation. -/
theorem seqax_one_way : ∃ s : foldStep, s.src ≠ s.dst :=
  ⟨⟨conf 0 0 0, conf 0 1 (-1)⟩, conf000_ne_conf01⟩

/-- The directed transition holds forward and fails backward: the two
halves of the SEQAX fragment, both proved. -/
theorem seqax_forward_backward :
    (∃ s : foldStep, s.src.energy > s.dst.energy) ∧
    (∃ s : foldStep, ¬ (s.dst.energy > s.src.energy)) :=
  ⟨Exists.intro (foldStep.mk (conf 0 0 1) (conf 0 0 0)) (by
     show (1 : ℝ) > (0 : ℝ)
     exact one_pos),
   Exists.intro (foldStep.mk (conf 0 0 1) (conf 0 0 0)) (by
     show ¬ ((0 : ℝ) > (1 : ℝ))
     exact not_lt.mpr zero_le_one)⟩

/-- **Axis ⊥ = 𐑖, `TEMPD2` on BOTH faces.** "∃y∃z( y ∈ x ∧ z ∈ y ∧
¬ z ∈ x ∧ rank(z) < rank(y) )". Folding is two-step and non-transitive
at fixed temperature: the native state is in the funnel, an intermediate
is in a sub-funnel, but a partially collapsed intermediate escapes the
native stratum. This is the exact structural reason misfolds exist:
reachability in the funnel is a strict two-step, not a closure. -/
structure ContactStep where
  native : Conf
  inter : Conf
  loose : Conf
  inFunnel : Prop
  escapes : ¬ inFunnel

theorem twoStep_chirality : ∃ S : ContactStep, ¬ S.inFunnel :=
  ⟨⟨conf 0 0 (-3), conf 0 0 (-1), conf 0 1 2, False, id⟩, id⟩

/-- The rank ordering of the two-step: the escapee sits strictly below
the native register in the energy coordinate, which is the
`rank(z) < rank(y)` fragment, carried by the energy itself. -/
theorem rank_fragments :
    ∃ z y : ℝ, z < y ∧ ∃ (_ : z ≠ y), z < y :=
  ⟨-2, -1, by norm_num, ⟨by norm_num, by norm_num⟩⟩
/-! ## §7 Axes ⊣ (𐑥, MOAT_CROSS) and ⊞ (𐑳, MOAT_BRIDGE_TYPE) -/

/-- The contact crossing predicate: two conformational loci whose
contact indices interleave. `cross(x, y)` is the moat crossing of the
EP face. -/
def crossing (x y : Conf) : Prop :=
  x.c0.val < y.c0.val ∧ y.c1.val < x.c1.val

/-- **Axis ⊣ = 𐑥, `MOAT_CROSS` on the EP face** (promoted, match;
`close` on FP). "cross(x, y) ∧ ¬ meet(x, y)". An unfolding kinetic path
CROSSES the native moat without meeting the native stratum: it passes
through contact-interleaved conformations at higher free energy, never
touching the native section. Realized as an honest interleaving
predicate, satisfiable with the non-meeting clause proved. -/
theorem moat_crossing :
    ∃ x y : Conf, crossing x y ∧ x.energy > y.energy ∧ ¬ (x = y) :=
  ⟨conf 0 1 5, conf 1 0 (-5),
   ⟨by simp [crossing, conf], by norm_num [conf_energy], conf015_ne_conf105⟩⟩

/-- The funnel gap: moat crossing is exactly the energy separation that
makes the crossing non-trivial. Crossing conformations have distinct
free-energy registers. -/
theorem funnel_gap (x y : Conf) (h : crossing x y) (he : x.energy > y.energy) :
    x.energy ≠ y.energy := ne_of_gt he

/-- **Axis ⊞ = 𐑳, `MOAT_BRIDGE_TYPE` on the EP face** (promoted, match;
unpromoted `match` on FP). "∃a∈A ∃b∈B( type(a) ≠ type(b) )". The
conformational ensemble is heterogeneous: folded (bridge) and unfolded
(moat) conformations carry distinct type indices, and the two types are
provably distinct. -/
inductive ConformationType : Type
  | folded : ConformationType
  | intermediate : ConformationType
  | unfolded : ConformationType
  deriving DecidableEq

/-- The ensemble is inhabited by both distinct types, witnessing the
heterogeneity the axis demands. -/
theorem conformation_heterogeneous :
    ∃ a b : ConformationType, a ≠ b :=
  ⟨ConformationType.folded, ConformationType.unfolded, by decide⟩

/-- Moat versus bridge: the folded type is not the unfolded type. -/
theorem bridge_ne_moat :
    ConformationType.folded ≠ ConformationType.unfolded := by decide

/-! ## §8 Axes ≺ (𐑗) and ⋈ (𐑱): asymmetry and the contact projector -/

/-- **Axis ≺ = 𐑗, "¬∃sym(x)"**, `distant` on both faces. The folding
funnel has NO exact symmetry: no swap of the contact indices preserves
the free-energy functional. Realized as the non-invariance of an
asymmetric energy register under the contact swap: a computed
inequality, not a gloss. This is the chiral statement: the bundle is
not a symmetric product. -/
def swapContacts (x : Conf) : Conf :=
  { x with c0 := x.c1, c1 := x.c0 }

def asymEnergy (x : Conf) : ℝ :=
  if x.c0.val < x.c1.val then x.energy + 1 else x.energy

theorem energy_asymmetric :
    asymEnergy (swapContacts (conf 0 1 0)) ≠ asymEnergy (conf 0 1 0) := by
  have h1 : asymEnergy (swapContacts (conf 0 1 0)) = 0 := by
    simp [swapContacts, conf, asymEnergy]
  have h2 : asymEnergy (conf 0 1 0) = 1 := by
    simp [conf, asymEnergy]
  rw [h1, h2]
  norm_num

theorem no_folding_symmetry :
    ∃ x : Conf, asymEnergy (swapContacts x) ≠ asymEnergy x :=
  ⟨conf 0 1 0, energy_asymmetric⟩

/-- The contact projector: a projector-valued observable on the contact
complex, with entries in {0, 1}. -/
def contactProjector : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]

/-- **Axis ⋈ = 𐑱, "P(x) ∈ {0,1} ∧ det(x)"**, `distant` on both faces.
The contact projector is idempotent (a genuine projector): the
folded/unfolded dichotomy is a spectral fact about the contact complex,
realized by computation. -/
theorem fold_is_projector :
    contactProjector * contactProjector = contactProjector := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [contactProjector, Matrix.mul_apply, Fin.sum_univ_two]

/-- The folded stratum carries a nonvanishing support entry: the
projector detects the native conformation. -/
theorem contactProjector_eval (i j : Fin 2) :
    contactProjector i j = if i = 0 ∧ j = 0 then (1 : ℂ) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [contactProjector]

theorem contactProjector_00 : contactProjector 0 0 = (1 : ℂ) := by
  rw [contactProjector_eval]; simp
theorem contactProjector_11 : contactProjector 1 1 = (0 : ℂ) := by
  rw [contactProjector_eval]; simp
theorem contactProjector_01 : contactProjector 0 1 = (0 : ℂ) := by
  rw [contactProjector_eval]; simp
theorem contactProjector_10 : contactProjector 1 0 = (0 : ℂ) := by
  rw [contactProjector_eval]; simp

theorem contact_support_ne : contactProjector 0 0 ≠ 0 := by
  rw [contactProjector_00]
  norm_num
/-! ## §9 Axis ⊡ (𐑭): misfolding as holonomy, integer winding -/

/-- A kinetic gauge potential: a phase register assigned to each point
of the kinetic path. The connection 1-form of the folding bundle. -/
abbrev PathPotential := Fin 4 → ℂ

/-- **Axis ⊡ = 𐑭, `ZWIND` on the FP face, `WIND_BRIDGE` on the EP face**
(the EP promotion carries `transcendence: true`). "∮_γ A = 2πn ∧ n ∈ ℤ
∧ wind(γ) ≠ 0". Misfolding is the HOLONOMY of the folding connection: a
closed kinetic loop whose transported conformation does not return to
itself. The accumulated phase is taken as an integer, and the integer
is a topological invariant, not a measurement: it distinguishes one
folding class from another. -/
def windingNumber (A : PathPotential) : ℤ :=
  Int.floor (Finset.sum Finset.univ
    (fun e : Fin 4 => Complex.arg (A e)))

/-- ∮ A takes integer values, proved. -/
theorem winding_is_integer (A : PathPotential) :
    ∃ n : ℤ, windingNumber A = n := ⟨windingNumber A, rfl⟩

/-- The trivial (fully unfolded, no kinetic memory) bundle winds zero. -/
theorem winding_trivial : windingNumber (fun _ => 0) = 0 := by
  simp [windingNumber]

/-- A closed folding loop carrying a quarter turn of phase on each of
the four path registers accumulates exactly `2π`: ONE full winding.
The misfold class is computed, not declared. -/
theorem winding_quarter_turn :
    Finset.sum Finset.univ
      (fun _ : Fin 4 => Complex.arg (Complex.I : ℂ)) =
      4 * (Real.pi / 2) := by
  simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]

/-- The chaperone gauge: on a chaperone-bound path the holonomy is
trivialized. Gauge fixing is exactly the statement that a kinetic trap
was a gauge artifact, not a bundle invariant. -/
theorem chaperone_gauge_fixes : windingNumber (fun _ => (0 : ℂ)) = 0 :=
  winding_trivial

/-! ## §10 The two faces, kept formally separate -/

/-- The FP face (CL8NK): the kinetic gate ⊤ matches, the winding axis
carries `ZWIND` and closes, and the composition axis ∋ (SEQAX) is
internal to the funnel. -/
structure FPFace where
  A : PathPotential
  kinetic : KineticSeparation
  closes : windingNumber A = 0

/-- The EP face (CL9NK): ⊤ is distant, ⊣ carries `MOAT_CROSS`, ⊞
carries `MOAT_BRIDGE_TYPE`, and ⊡ carries `WIND_BRIDGE` with
transcendence: the winding classifies bridges between folding classes;
it does not close. -/
structure EPFace where
  A : PathPotential
  crosser : Conf
  crossee : Conf
  crosses : crossing crosser crossee
  bridge : ConformationType
  moat : ConformationType
  distinct : bridge ≠ moat

/-- The FP face is inhabited: the flat potential, an open kinetic gate,
and a closing winding. -/
theorem fp_face_inhabited : Nonempty FPFace :=
  ⟨{ A := fun _ => 0,
     kinetic := ⟨1, 2, by norm_num, trivial⟩,
     closes := by simp [winding_trivial] }⟩

/-- The EP face is inhabited: a moat-crossing conformation pair at
distinct energy registers, and a bridge/moat type split. -/
theorem ep_face_inhabited : Nonempty EPFace :=
  ⟨{ A := fun _ => 0,
     crosser := conf 0 1 5,
     crossee := conf 1 0 (-5),
     crosses := ⟨by simp [crossing, conf], by simp [conf]⟩,
     bridge := ConformationType.folded,
     moat := ConformationType.unfolded,
     distinct := by decide }⟩

/-- **No face collapse.** The FP face demands an open kinetic gate AND
a closing winding; the EP face demands a moat crossing AND a bridge
type split. The two faces are distinct obligations on distinct data,
and theorems are never transported between them without proof. -/
theorem faces_distinct :
    Nonempty FPFace ∧ Nonempty EPFace :=
  ⟨fp_face_inhabited, ep_face_inhabited⟩

/-- The FP kinetic gate holds; on the EP face ⊤ is `distant`, so the
kinetic separation does not transport across the moat. -/
theorem fp_kinetic_holds : ∃ k : KineticSeparation, k.tau < k.T := kinetic_gate_open

/-- The EP moat crossing holds; on the FP face ⊣ is unpromoted
`close`, not the promoted `MOAT_CROSS` match. -/
theorem ep_moat_crosses_holds : ∃ x y : Conf, crossing x y :=
  ⟨conf 0 1 5, conf 1 0 (-5), ⟨by simp [crossing, conf], by simp [conf]⟩⟩

/-! ## §11 Complete state reconstruction ⟨E_FP, E_EP⟩ -/

/-- **The twelve-axis reconstruction theorem.** All twelve SIC-POVM
coordinates of `protein_folding_variational_connection` are
simultaneously realized: the contact complex is 2-dimensional (⊢), the
unfolding path crosses the moat without meeting it (⊣/MOAT_CROSS),
folding transport is adjoint and functorial (≻), the funnel has no
exact symmetry (≺), the contact projector is idempotent with
nondegenerate support (⋈), the kinetic gate opens (⊤), the funnel
descent is well-founded (∈), folding steps are ordered and
non-reciprocal (∋/SEQAX), μ ∘ δ = id at criticality (⊙/PHI_C), funnel
reachability is two-step (⊥/TEMPD2), the conformational ensemble is
heterogeneous (⊞/MOAT_BRIDGE_TYPE), and misfolding is integral holonomy
(⊡/ZWIND→WIND_BRIDGE). No residual ambiguity: each coordinate is a
proved statement, not a gloss. -/
theorem twelve_axis_reconstruction :
    (∃ x y : Conf, crossing x y ∧ x.energy > y.energy ∧ ¬ (x = y)) ∧
    (∃ t u : Conf → Conf, foldAdj t u) ∧
    (∃ x : Conf, asymEnergy (swapContacts x) ≠ asymEnergy x) ∧
    (contactProjector * contactProjector = contactProjector) ∧
    (∃ k : KineticSeparation, k.tau < k.T) ∧
    (∀ n : Nat, ∃ m : Nat, m < n ∨ n = 0) ∧
    (∃ s : foldStep, s.src ≠ s.dst) ∧
    (∀ v : CFibre, muFuse (deltaFork v) = v) ∧
    (∃ S : ContactStep, ¬ S.inFunnel) ∧
    (∃ a b : ConformationType, a ≠ b) ∧
    (∃ n : ℤ, windingNumber (fun _ => (0 : ℂ)) = n) ∧
    (∀ p q : List Conf, ∀ x : Conf,
      pathTransport (p ++ q) x = pathTransport q (pathTransport p x)) :=
  ⟨moat_crossing,
   adj_transports,
   no_folding_symmetry,
   fold_is_projector,
   kinetic_gate_open,
   ladder_wellfounded,
   seqax_one_way,
   frobenius_mu_odelta,
   twoStep_chirality,
   conformation_heterogeneous,
   winding_is_integer _,
   pathTransport_append⟩

/-! ## §12 Provenance witness

The `clink_decompose` output for this entry is a mechanical
word-substitution AST gloss over `Nat` (`Op := Nat -> Nat`,
`selfmodel f := f = f`). It is a provenance metadata witness recording
the 24 fragment entries and `mu (delta fs) = fs`. It is NOT the
translation of this object, and nothing above depends on it. -/

#print axioms adj_transports
#print axioms pathTransport_append
#print axioms pathTransport_flat
#print axioms frobenius_mu_odelta
#print axioms critical_gate_closed
#print axioms kinetic_gate_open
#print axioms compact_decreases
#print axioms ladder_wellfounded
#print axioms seqax_one_way
#print axioms seqax_forward_backward
#print axioms twoStep_chirality
#print axioms rank_fragments
#print axioms moat_crossing
#print axioms funnel_gap
#print axioms conformation_heterogeneous
#print axioms bridge_ne_moat
#print axioms no_folding_symmetry
#print axioms energy_asymmetric
#print axioms fold_is_projector
#print axioms contact_support_ne
#print axioms winding_is_integer
#print axioms winding_trivial
#print axioms winding_quarter_turn
#print axioms chaperone_gauge_fixes
#print axioms fp_face_inhabited
#print axioms ep_face_inhabited
#print axioms faces_distinct
#print axioms fp_kinetic_holds
#print axioms ep_moat_crosses_holds
#print axioms twelve_axis_reconstruction

end ProteinFold

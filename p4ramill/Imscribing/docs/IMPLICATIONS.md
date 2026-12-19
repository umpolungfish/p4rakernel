# Implications of the Shintani tower implementation

Status notes: every theorem named below is compiled in this repository
(`lake build Imscribing`, 8114 jobs, zero errors, zero `sorry`). The
document separates what is proved from what it would take to finish
the classical Stark-unit argument, so the remaining gaps are visible
rather than papered over.

## What is now proved

1. **Cone tiling (Layer 1).** For `ε > 1`, every point of the positive
   quadrant lies in exactly one `ε`-translate of the half-open cone
   (`ShintaniBase.existsUnique_shintani_translate`). This is the
   geometric heart of Shintani's decomposition, and it is unconditional
   real analysis: floor-function bookkeeping in `log` coordinates.

2. **Finite representative extraction (Layer 2).** For each embedded
   lattice coset, the ray-class representatives inside the fundamental
   parallelepiped form an explicit `Finset` (`parallelepipedReps`), the
   membership characterization is exact
   (`mem_parallelepipedReps_iff`), and the search box is justified by a
   Cramer-rule bound (`coord_bound`). Finiteness is constructive, not
   an appeal to compactness.

3. **Ideal basis.** Every nonzero ideal in a quadratic field is free of
   rank 2 over `ℤ` (`nonzeroIdealZBasis`), with explicit generators
   (`extractIdealGenerators`, spanning plus independence clauses in
   `𝓞 F`). This is the lattice input the coset construction consumes.

4. **Barnes double-sine algebra (Layer 3).** Given a model satisfying
   Lerch's formula `ζ₂'(w) = log Γ₂(w) − log ρ₂`, reflection symmetry
   of the value, and positivity of `Γ₂`, the paired derivative kills
   the modular constant exactly:
   `ζ₂'(ω−w) − ζ₂'(w) = log S₂(w)`, and the character sum collapses to
   `Σ χ(c) Σ_{r∈R(c)} log S₂(r₁)` (`shintani_L_deriv_zero_formula`).
   The `ρ₂`-cancellation is the reason the Shintani route produces an
   elementary closed form at all, and it is now a checked algebraic
   identity rather than folklore. The convergent region is no longer
   part of that conditional: `ShintaniBarnesAnalytic` defines
   `barnesDoubleZeta` for real `s > 2`, proves absolute summability by
   comparison with `C·(1+m)^(-s/2)(1+n)^(-s/2)`
   (`summable_barnesTerm`), and proves the summed Mellin formula
   `Γ(s)·ζ₂(s;w,ω) = ∫₀^∞ t^(s-1)e^(-wt) /
   ((1-e^(-ω₁t))(1-e^(-ω₂t))) dt`
   (`gamma_mul_barnesDoubleZeta_eq_integral`), with each single term
   `∫₀^∞ t^(s-1)e^(-λt) dt = λ^(-s)Γ(s)` and the pointwise geometric
   factorization proved separately. What remains assumed in the Layer-3
   interface is only the continuation of that object to `s = 0`.

5. **Stark unit extraction (Layer 4).** Exponentiating the Layer-3
   derivative sum gives the character-weighted product of partial
   double-sine products (`exp_L_deriv_zero_eq_starkUnit`), and the
   Artin action on such products is exact relabelling
   (`artin_map_starkCombination`). The Galois covariance is a finite
   computation on indices, proved once and for all.

6. **Class number derived, not assumed.** `StarkDirichletClassNumber`
   proves the Dirichlet formula `2·h_F·log ε = √D·L(1, χ_D)` from
   Mathlib's analytic class number formula plus the factorization
   `ζ_F = ζ·L(χ_D)`. At `D = 4190205`, combined with the Kronecker
   closure and the shipped derivative evaluation
   `L'(0,χ) = 64·log ε₂₀₄₈`, it derives `classNumber F = 64`. The
   class number is determined by the regulator equation with the
   nonzero `log ε` cancelling; no census-style hypothesis remains.

7. **Master closure.** `shintani_master_closure` bundles the five
   conclusions (tiling, representatives, positivity, exponential
   identity, Artin covariance) from a single payload, and
   `grand_shintani_stark_synthesis_d2048` joins it to the unconditional
   master theorem at `d = 2048`, with the Stark unit closing the
   Kronecker period as `ε^64`.

## What this does to the surrounding codebase

- The `classNumber` slot of the older `StarkAnalyticInputs` structure
  and the `h` input of `knr_from_class_number_formula` are no longer
  the bottleneck: the Dirichlet module supplies the value. Any audit
  that previously listed `h(F) = 64` as an assumed input should now
  list it as derived.
- The Barnes analytics now have a convergent-region foundation
  (`ShintaniBarnesAnalytic`, one additional build job): the Mellin
  integral identity for `s > 2` is proved from Mathlib's Gamma integral
  and `integral_tsum_of_summable_integral_norm`, so any audit listing
  the Mellin formula itself as assumed should now list only its
  continuation to `s = 0` as assumed.
- The Pell tower (`StarkTower2k`) now has a corrected quartic. Any
  downstream algebra that consumed the blueprint's
  `X⁴−(2^k−1)X²+1` was consuming a false statement at every `k`; the
  corrected coefficient `((2^k−1)²−2)` is the one to propagate.
- Import closure: all 87 `Imscribing` modules are now reachable from the
  three focus files (`Stark_Resolution`, `ShintaniMasterClosure`,
  `StarkDirichletClassNumber`); the five previously outside modules are
  wired in with live references: `ShintaniBarnesAnalytic` via
  `shintani_barnes_mellin_convergent`, `StarkTower2k` via
  `package_eps_eq_pellUnit_eleven`, `StarkDualLimitEven4` and
  `StarkChirpEven4` via `stark_chirp_eval_even_general` and
  `stark_gauss_odd_three_general` in `Stark_Resolution`, and `StarkAudit`
  imported by `StarkDirichletClassNumber` as the audit gate in the focus
  cone. All four new theorems depend only on
  `[propext, Classical.choice, Quot.sound]`.
- The SIC orbit cardinality at level 11 is available in two
  independent forms: the symbolic `SIC2k.mlOrbit_card_11` (regular
  action on phase space) and the shipped `mlOrbit 11 = 4^11` inside
  the unconditional master theorem. They agree numerically, which is
  the consistency check the grand synthesis records.

## What is NOT proved (the remaining open inputs)

The tower is a conditional-to-unconditional bridge with named gaps
in Layer 3's instantiation, plus the period-unit identification noted
under Consequences below. The convergent-region Mellin formula for
`s > 2` is proved; the gaps are:

1. **Trig shift.** `S₂(w+ω₁) = 2 sin(πw/ω₂) S₂(w)` is not proved. It is
   the functional equation that turns the double-sine product into a
   finite sine product over the period lattice, i.e. the step that
   identifies the abstract `S₂` with the classical Barnes double sine.
   Without it, `BarnesDoubleZetaModel` is an axiomatized interface:
   everything downstream is proved, but the interface itself is
   assumed.

2. **Continuation to `s = 0`.** The convergent-region zeta function
   and its Mellin formula are now constructed for `s > 2`
   (`ShintaniBarnesAnalytic`). The model's `zetaVal`/`zetaDeriv` are
   still not constructed: what remains is analytic continuation of
   that Mellin integral (equivalently of the series) to `s = 0`, with
   value given by the Bernoulli polynomial `B_{2,2}` and derivative
   by Lerch's formula. The theorem `shintani_L_deriv_zero_formula`
   therefore still reads: *if* a Barnes double-zeta model exists with
   Lerch's formula, *then* the derivative sum is the double-sine sum.
   Assembling a concrete `BarnesDoubleZetaModel` instance from the
   continued object is the analytic work that remains.

Closing the continuation and the trig shift converts the whole tower
into a complete, unconditional proof of the Shintani evaluation of
`L'(0, χ)` for real quadratic fields, with the Stark unit exhibited
explicitly. Until then, the correct statement of the achievement is:
the combinatorial, algebraic, and Galois-theoretic skeleton of
Shintani's argument is fully formalized, and the convergent-region
analytic object (`s > 2`, with its Mellin formula) is constructed;
the remaining analytic flesh (continuation to `s = 0` and the
trig-shift functional equation) is isolated in one named interface.

## Consequences if the inputs are closed

- **Stark's conjecture, real quadratic case, by Shintani's method:**
  `exp(L'(0,χ))` would be exhibited as an explicit algebraic unit in
  the ray class field, with the Artin covariance already proved. The
  remaining steps are the continuation to `s = 0` and, after the trig
  shift, the unit-index computation
  identifying the abstract period unit with `epsilonReal 2048`; the
  `package4190205` instance pins the period at `D = 4190205`, so this
  identification is a finite verification, not a new theory.
- **Effective computation:** `parallelepipedReps` is a concrete
  algorithm (bounded box, filter, image), and the convergent-region
  zeta function is an explicit absolutely convergent series with a
  proved Mellin integral form (`s > 2`). With the continuation to
  `s = 0` instantiated, `L'(0,χ)` computations become executable
  enumerations over representatives, which is how the classical
  numerical checks of Stark units are done.
- **Template value:** the same four-layer decomposition (tiling →
  representatives → double-sine algebra → exponential unit) applies to
  totally real fields of higher degree with `S₃`, `S₄`, ... in place
  of `S₂`. Layers 1, 2, and 4 generalize by replacing `PeriodPair`
  with a period cone; Layer 3 is where the multiple-sine theory
  lives. Formalizing the pattern once, as here, is what makes the
  higher-degree attempt a research project rather than a rewrite.

## Failure modes worth remembering

- The blueprint's false quartic is a warning about the whole
  exercise: plausible-looking polynomial identities in this area fail
  silently, and only the checked proof caught it.
- The layer-3 interface assumption is easy to over-read. Any summary
  claiming "Stark's conjecture is proved" from this codebase alone
  overstates: what is proved unconditionally is the master theorem at
  `d = 2048` (Shintani-independent route) and the derived class
  number given that route's derivative value. The Shintani route
  itself is complete modulo the named analytic inputs: continuation
  to `s = 0` (the `s > 2` Mellin formula is proved) and the trig
  shift.
- `norm_num`-evaluated numerals introduce `Lean.ofReduceBool` /
  `Lean.trustCompiler` into the axiom footprints of
  `classNumber_F_eq_64` and the grand synthesis. This is kernel-level
  computation trust, standard for concrete numerals, but it means
  those two theorems are not in the pure three-axiom class that
  `dirichlet_class_number_formula` enjoys.

## Suggested next steps, in order

1. Continue the proved convergent-region Mellin integral
   (`gamma_mul_barnesDoubleZeta_eq_integral`, `s > 2`) to `s = 0`,
   via the Hankel-contour / Hurwitz functional-equation route, and
   assemble a concrete `BarnesDoubleZetaModel` instance with
   `zetaVal = B_{2,2}` and Lerch's derivative formula. This
   discharges the interface assumption in
   `shintani_L_deriv_zero_formula`.
2. Prove the trig shift `S₂(w+ω₁) = 2 sin(πw/ω₂) S₂(w)` for the
   concrete model from step 1, using `Complex.Gamma` reflection
   through the integral representation, identifying the abstract
   `S₂` with the classical Barnes double sine.
3. Instantiate `BarnesDoubleZetaModel` at `ω = (1, ε₂₀₄₈)` and identify
   its `eps` with `epsilonReal 2048`, closing the period match in the
   grand synthesis (dropping the hypothesis `h_d2048_period`).
4. Replace the `norm_num` numeral evaluations in
   `classNumber_F_eq_64` with `decide`-free arithmetic to bring its
   footprint back to the three standard axioms.

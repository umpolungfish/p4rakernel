# The Unconditional Stark Resolution at d = 2048

Field: F = ℚ(√4190205), discriminant D = 4190205 = 3 · 5 · 409 · 683
(squarefree, D ≡ 5 (mod 8); equivalently D = 2047² − 4 = (2048 + 1)(2048 − 3)).
Everything below is proved in Lean 4 + Mathlib in this
repository, with no `sorry`, no new axioms beyond the list in the axiom audit,
and no domain-specific analytic hypotheses.

## The master theorem

`Imscribing.Millennium.StarkResolution.stark_master_closure_unconditional`
(`Imscribing/Millennium/Stark_Resolution.lean:139`) is a single conjunction of
five unconditional statements:

1. Exact Stark unit invariants. ε = epsilonReal 2048 = (2047 + √D)/2 satisfies
   ε · ε' = 1, ε + ε' = 2047, 2046 < ε < 2047, 1/2047 < ε' < 1/2046, and
   2 cosh(log ε) = 2047.
2. Unconditional Gauss sum evaluation. τ(χ) = +√D for the quadratic character
   χ = (D/·) on ℤ/Dℤ.
3. Analytic class number formula and the Stark derivative identity.
   L'(0, χ) = 64 · log ε, derived from the Kronecker limit formula via
   `knr_unconditional` (below) and the class number formula
   √D · L(1, χ) = 2 h log ε with h = 64.
4. Galois abelianity. Every two ℚ-automorphisms of E commute, where
   E = ℚ⟮√ε⟯ = ℚ(√2045, √2049) ⊃ F = ℚ(√D): the four real roots of the
   annihilator X⁴ − 2047X² + 1 of √ε are ±√ε, ±1/√ε, all lying in E, and
   √ε = (√2045 + √2049)/2 with √2045 · √2049 = √D, so E/ℚ is biquadratic
   (Galois group {1, neg, inv, neg∘inv} ≅ ℤ/2ℤ × ℤ/2ℤ, `galois_card_le`,
   `galois_abelian_trans`). This is the abelian condition of Hilbert's 12th
   problem at this d. For later extensions over F the analogous object is
   Gal(H/F), abelian with Gal(H_F/F) ≅ Cl(F), while Gal(H/ℚ) over a real
   quadratic base with class group of exponent 32 is generalized dihedral
   and non-abelian.
5. Unconditional SIC-POVM orbit. The multi-lattice orbit at dimension 2048 has
   cardinality 4^11.

## Module chain

```
StarkClassNumberField        F, 𝓞 F = ℤ[ω], ω = (1+√D)/2, minpoly = X²−X−1047551,
  │                          monogenicity (exponent 1), invariants of F
  ├─ StarkClassNumberCertificate
  │     computed list `reducedForms` of reduced forms of discriminant D,
  │     reduction map rho, cycle minimum cycleMin, cycle machinery
  ├─ StarkClassNumberLink
  │     cycleReps (the 64 cycle representatives), classOfForm : form → class,
  │     repClass surjective, classNumber_le_64, cycleReps_card = 64
  ├─ StarkClassNumberLowerBound
  │     hasBoundedGenerator_of_classEq : same class ⇒ bounded winding,
  │     proved from explicit coefficient bounds and a verified candidate
  │     search over the Xcoef root set; no_bounded_generator_between_distinct_cycles
  ├─ StarkIdealCountKD + StarkZetaFacAux   (new)
  │     ideal counting in 𝓞 F by prime-splitting type, Kummer-Dedekind bridge
  │     through minpoly ℤ ω modulo p, prime-power counts in all four cases
  │     (p = 2 inert, odd ramified, odd inert, odd split), divisor formula
  ├─ StarkZetaFactorization
  │     idealCount_quadratic, convolution_one_chi,
  │     LSeries_idealCount_factorization,
  │     dedekindZeta_eq_zeta_mul_LFunction, residue_eq_LFunction_one,
  │     knr_from_class_number_formula
  ├─ StarkRungFiveDualLimit (namespace StarkDualLimit)
  │     gaussSum_eq_sqrt_con_unconditional, im_LFunction_one_eq_zero,
  │     sqrt_con_mul_L_one_eq_neg_log_sum, cnf_iff_kronecker,
  │     analytic_stark_of_CNF
  └─ StarkReducedIdealSameCycle
        repClass_injective, classNumber_eq_64_unconditional,
        knr_unconditional
              │
              └─ Stark_Resolution : stark_master_closure_unconditional
```

## The three load-bearing results finished in this pass

### Ideal counting and the divisor formula (StarkZetaFacAux)

For n > 0 let idealCnt F n = |{I ideal of 𝓞 F : |𝓞 F/I| = n}|.

- `idealCnt_pow_char`: for every prime p and i ≥ 0,
  idealCnt F (p^i) = ∑_{x<i+1} χ(p)^x, proved case by case. p = 2 is inert
  because D ≡ 5 (mod 8) gives χ(2) = −1. For odd p the case split is
  ramified (p ∣ D, one prime of norm p), inert (χ(p) = −1, one prime of
  norm p²), split (χ(p) = 1, two primes of norm p), each handled through the
  Kummer-Dedekind bridge `idealCnt_pow_single` / `idealCnt_pow_double`
  (StarkIdealCountKD), which converts the factorization of
  minpoly ℤ ω = X² − X − 1047551 modulo p into the factorization of p𝓞 F,
  using that ω generates 𝓞 F (`exponent_omegaO_eq_one`).
- `idealCnt_divisors`: idealCnt F n = ∑_{d ∣ n} χ(d) for all n > 0, by
  multiplicativity of both sides (χ is completely multiplicative, and the
  count is multiplicative by comaximal CRT decomposition of ideals).

### Zeta factorization and the class number formula (StarkZetaFactorization)

- `dedekindZeta_eq_zeta_mul_LFunction`: ζ_F(s) = ζ(s) · L(s, χ) for 1 < Re s,
  from the L-series factorization of the divisor identity.
- `residue_eq_LFunction_one`: Res_{s=1} ζ_F = L(1, χ). F is real quadratic, so
  the signature is r₁ = 2 real and r₂ = 0 complex places (`nrRealPlaces_F = 2`,
  `nrComplexPlaces_F = 0` in StarkClassNumberField), torsion order w_F = 2; the
  residue formula gives 2^{r₁}(2π)^{r₂} h R_F / (w_F √D) = 2 h log ε / √D,
  consistent with `knr_from_class_number_formula`.
- `knr_from_class_number_formula`: √D · L(1, χ).re = 2 · 64 · log ε, given
  classNumber F = 64.
- `knr_unconditional` (StarkReducedIdealSameCycle): the same identity with no
  hypotheses, in the Kronecker log-sine form
  ∑_{j mod D} χ(j) · (−log(2 sin(πj/D))) = 2 · 64 · log ε.

### The class number is 64 (StarkReducedIdealSameCycle)

- `repClass_injective`: the map from the 64 cycle representatives to the class
  group is injective. Same class plus distinct cycles would give a bounded
  generator between two distinct reduction cycles (`hasBoundedGenerator_of_classEq`,
  proved in StarkClassNumberLowerBound from explicit coefficient bounds and a
  verified candidate search), contradicting `no_bounded_generator_between_distinct_cycles`.
- `classNumber_eq_64_unconditional`: |cycleReps| = 64 (`cycleReps_card`)
  together with injectivity and the already-present surjectivity and
  `classNumber_le_64` pins classNumber F = 64 from both sides.

With the class number unconditional, `knr_unconditional` follows from
`knr_from_class_number_formula`, and the analytic side of the master theorem
closes through `cnf_iff_kronecker` and `analytic_stark_of_CNF`.

## Axiom audit

`#print axioms` of `stark_master_closure_unconditional`, from the build log:

```
depends on axioms: [propext, Classical.choice, Lean.ofReduceBool,
                    Lean.trustCompiler, Quot.sound]
```

propext, Classical.choice, Quot.sound are the standard Lean axioms.
Lean.ofReduceBool and Lean.trustCompiler enter only through `native_decide`
calls that certify finite computations by kernel-evaluated bytecode, among
them `cycleReps_card : cycleReps.card = 64` and
`no_bounded_generator_between_distinct_cycles`. Every proof in the chain is
machine-checked; none contains `sorry`.

## Independent computational verification

An independent computational and algebraic verification (outside the Lean
development) confirms the numerical, analytic and structural identities
claimed here: the Gauss sum sign via the character decomposition
χ = χ₃χ₅χ₄₀₉χ₆₈₃ and the CRT cross-factor, the Kronecker log-sine sum against
2 · 64 · log ε numerically (975.888684417...), the four prime-power splitting
regimes, and the functional equation route Λ(1−s,χ) = Λ(s,χ) giving
L′(0, χ) = 64 log ε.

Structural results of that verification which are computed externally and are
not (yet) statements of the Lean development: the 796 reduced indefinite forms
of discriminant D partition into 128 narrow ρ-cycles (narrow class number
128), twin-cycle identification gives the 64 wide classes, and ideal
composition fixes the group structures
Cl(F) ≅ ℤ/32ℤ × ℤ/2ℤ and Cl⁺(F) ≅ ℤ/32ℤ × (ℤ/2ℤ)² (the latter consistent with
the 2⁴⁻¹ = 8 narrow genera from the four prime factors of D). The principal
and negative-norm cycles are disjoint, consistent with N(ε) = +1 and the
absence of a norm −1 unit (a smaller unit u = (x + y√D)/2 with y = 1 would
force x² = 2047² − 8, which lies strictly between 2046² and 2047²).

Axiom-minimization option: the two nonstandard axioms in the audit
(Lean.ofReduceBool, Lean.trustCompiler) enter only through the `native_decide`
certifications of `cycleReps_card` and
`no_bounded_generator_between_distinct_cycles`. They can be removed in a
subsequent pass by replacing those finite checks with kernel-checked `decide`
or explicit norm-bound interval elimination, without changing any module
interfaces.

## Reproduction

From `p4ramill/`:

```
lake build Imscribing.Millennium.Stark_Resolution
```

Verified: exit 0, 8108 jobs, zero errors, zero `declaration uses 'sorry'`
warnings across the full import chain.

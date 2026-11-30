# Uroboraeus Lean 4 mathematical-physics formalization

The canonical project spelling is **Uroboraeus**. It is used exactly in the main Lean namespace and all current source/package filenames.

Primary source: `UroboraeusMathematicalPhysics.lean` (standalone Lean 4 file importing `Mathlib`). The development is a chain of Lean modules with one top-level import:

- `UroboraeusMathematicalPhysics.lean` — carrier, mechanics, Lorentzian, gauge/Regge identities, SIC, thermodynamics, Fock/CAR and Clifford parity.
- `UroboraeusGaugeRepresentations.lean` — represented `gl(5)` matrix-unit algebra and invariant `gl(3) ⊕ gl(2)` matter branching.
- `UroboraeusFlavor.lean` — family mass-basis commutator identities, cyclic-symmetry breaking by nondegenerate masses, and generation-wise anomaly scaling.
- `UroboraeusJarlskog.lean`, `UroboraeusCKM.lean`, and `UroboraeusMassMixing.lean` — commutator-cube CP invariant, explicit CKM parameterization, and CKM spectral-cycle bridge.
- `UroboraeusSpectral.lean`, `UroboraeusPMNS.lean`, and `UroboraeusSpectralInvariants.lean` — spectral bases, leptonic mixing, positivity, determinants, characteristic polynomials, traces, and Newton identities.
- `UroboraeusYukawa.lean` — family-index symmetry selection rules for the Spin(10) `10`, `120`, and `126` Yukawa channels.
- `Uroboraeus.lean` — top-level import of the complete development.

The namespace hierarchy is:

- `Uroboraeus`
- `Uroboraeus.Physics`
- `Uroboraeus.Physics.Refinement`
- `Uroboraeus.Physics.Lorentzian`
- `Uroboraeus.Physics.Variational`
- `Uroboraeus.Physics.Fermions`
- `Uroboraeus.Physics.CanonicalFock`

## Mathematical-physics contents

### 1. Classical mechanics and global histories

- Isotropic conserved spherical flux and inverse-square radial scaling.
- Newtonian inverse-square pair forces, action-reaction, centrality, pairwise torque cancellation, and cancellation of total internal force in every finite `n`-body system.
- For positive masses, mass-weighted Newtonian accelerations sum to zero; internal forces alone therefore give zero center-of-mass acceleration.
- Global Volterra history operator and recovery of its initial data.
- A differentiable Newtonian trajectory specification with positive masses, collision avoidance, and the coordinatewise acceleration equation.

### 2. Filtration geometry and Lorentzian kinematics

- Exact Hadamard orthogonality and congruence between the filtration quadratic form and the proposed primitive-coordinate `(1,3)` form.
- The filtration metric operator `ηq = (1/2)J₄ - I₄` and its eigensplitting: eigenvalue `+1` on the common mode and `-1` on the sum-zero difference space.
- Characterization of the future causal cone by `dt ≥ 0` and `|dx|² ≤ dt²`.
- Explicit boosts in one spatial direction, parameterized by `c²-s²=1`, preserve both the Minkowski quadratic form and its bilinear polarization; nullity is invariant under the boost.
- The formalization retains the source's distinction between obtaining the `(1,3)` quadratic form and deriving the physical Lorentzian dynamics/continuum Lorentz invariance from the re-entry process.

### 3. Quantum information and SIC reconstruction

- Dimension-four SIC Gram matrix with diagonal entries `1` and off-diagonal entries `1/5`.
- Exact Gram action and inverse reconstruction coefficients.
- Separate normalized probabilities `pᵢ = Tr(ρΠᵢ)/4` from trace values `xᵢ = Tr(ρΠᵢ)`, with the corresponding coefficient conversion.
- A dimension-parameterized SIC Gram formula on `Fin (d^2)`: for `d > 0` and normalized probabilities summing to one, the coefficients `((d+1) pᵢ - 1/d)` sum to one and the Gram action returns `d pᵢ`, i.e. the unnormalized trace overlaps.
- The existence of an actual complex projective SIC family with this Gram matrix, the construction of concrete projectors, and their informational completeness remain explicit construction targets.

### 4. Gauge theory and discrete gravitation

- Discrete edge transport, plaquette holonomy, and endpoint conjugation under local gauge transformations.
- Operator Jacobi identity and the corresponding operator Bianchi identity.
- Regge deficit angles and additive Regge action.
- Anisotropic gauge-curvature energy and its isotropic-coupling limit.
- Exact finite first-variation identities for a Regge hinge term under area increments and for a quadratic gauge-curvature component.
- A finite-dimensional Schläfli cancellation theorem reduces the Regge first-variation sum to deficit times area variation when the area-weighted deficit variation sums to zero.
- These finite variation identities are not identified with the full edge-length Regge equations or the full covariant Euler–Lagrange Yang–Mills equations. Those require the complete geometric/differential variation setup.

### 5. Particle physics and fermionic operators

- Five-mode parity completion and the exact `16 = 1 + 10 + 5` even-exterior-degree count.
- Exact `3+2` hypercharge multiplicities, one-generation component count, and the listed perturbative anomaly-cancellation identities.
- Three-family spectral cubic, diagonal-operator commutativity, and exceptional-point doublet normal form.
- `Fermions.CARSystem` gives an abstract represented creation/annihilation system with the CAR relations as explicit hypotheses. From those relations, the file proves the ten Majorana anticommutator blocks.
- **New concrete Fock realization (`Physics.CanonicalFock`):**
  - Occupation basis `Finset (Fin 5)` and complex coefficient-function Fock space.
  - Ordered-mode/Jordan–Wigner sign `(-1)^(number of occupied modes below i)`.
  - Explicit complex-linear creation and annihilation endomorphisms.
  - The three CAR relations proved by finite computation on the 32 occupation basis states, rather than assumed as structure fields.
  - Explicit occupation-number operators `Nᵢ = aᵢ† aᵢ`, their basis action, idempotence, and pairwise commutativity.
  - A concrete `CARSystem` assembled from these maps, and hence ten concrete Majorana endomorphisms satisfying the Clifford relations.
  - The occupation parity operator is an involution; each creation, annihilation, and Majorana generator anticommutes with it.
  - The even occupation-subset basis has cardinality 16 and the full five-mode basis has cardinality 32.
  - An explicit equivalence identifies the source's `FourBits` parity completion and native `TrilatticeState` carrier with the even five-mode occupation basis (`fourBitsFockEquiv`, `trilatticeFockEquiv`).
  - The positive-chirality/even-parity submodule is linearly equivalent to coefficient functions on the 16 even occupation subsets (`evenSectorEquiv`).
  - Every product of two Majorana generators commutes with parity and preserves the even-parity submodule. This proves the chiral-sector invariance of the represented Clifford bivectors.
- Exponentiation to a group-level Spin(10) representation, its group-law proof, and the native-operation intertwiner remain separate steps. The current main module proves the Clifford anticommutators and chirality preservation by bivectors; it does not claim a Spin group has already been constructed.

### 6. Represented gauge Lie algebra and matter branching (`UroboraeusGaugeRepresentations.lean`)

- The number-conserving bilinears `Eᵢⱼ = aᵢ† aⱼ` are constructed as endomorphisms of the explicit five-mode Fock space.
- Their commutators satisfy the exact `gl(5)` matrix-unit relation:
  `[Eᵢⱼ,Eₖₗ] = δⱼₖ Eᵢₗ - δₗᵢ Eₖⱼ`.
- The color and weak number operators are represented diagonal operators, with explicit occupation-basis actions.
- The joint eigenspaces of color number and weak number are defined as actual linear submodules of Fock space.
- Every block-diagonal matrix unit (both indices in the color block or both in the weak block) preserves every joint eigenspace. This is the represented `gl(3) ⊕ gl(2)` action.
- Each joint eigenspace is linearly equivalent to coefficient functions on precisely the corresponding occupation configurations (`blockWeightEquiv`). Thus its basis and multiplicity are explicit.
- The total number operator commutes with every `gl(5)` matrix unit; consequently the represented action preserves every fixed exterior-degree sector.
- The hypercharge operator is realized as `Y = -N₃/3 + N₂/2`, and its eigenvalue on a block `(p,q)` is proved to be `-p/3 + q/2`.
- The invariant block subspaces have the exact dimensions `1`, `3+6+1` in degree two, and `3+2` in degree four. These are the actual occupation-space branching multiplicities, not only an asserted particle table.
- Each block eigenspace is proved to be supported exactly on its corresponding occupation basis, with an explicit linear equivalence to coefficient functions on that finite basis.
- All six matter blocks are proved to lie in the even-parity/chiral sector. Every even occupation basis element is classified into one of these six block sectors; their dimensions sum to 16.
- The result is a Lie-algebra/matrix-unit-level construction. It does not yet exponentiate to the global compact groups `SU(5)` or `S(U(3)×U(2))`, nor prove the native trilattice-to-Fock intertwining of the gauge generators.

### 7. Tensor refinement and combinatorial entropy

- Exact one-site support-fiber multiplicities `1,3,3,9`.
- For an arbitrary length-`n` support pattern `c`, the full refinement fiber is equivalent to the product of its one-site fibers.
- Exact multiplicity law `|Fiber(c)| = 3^(supportWeight(c))`.
- Exact partition of the full refined carrier by support fibers and the count `16^n` of full configurations.
- The four independent aggregate-coordinate grid has `(n+1)^4` points.
- The fixed-macrostate cardinal is exactly `∏ a : Fin 4, Nat.choose n (k a)`.
- The four-coordinate Shannon entropy is bounded above by `4 * log 2`, with equality at the central configuration `p a = 1/2` for every coordinate.
- The support-retraction entropy `h(p) + p * log 3` is bounded above by `log 4`, with equality at `p = 3/4`.
- The Hessian/Taylor expansion of the four-coordinate entropy around the central state, the finite-`n` Stirling-limit theorem, and a physical probability/measure interpretation remain separate targets. Counting identities alone do not assert a dynamical probability law.

## Immediate next formalization targets

1. Construct the group-level `Spin(10)` action by exponentiating the represented Clifford bivectors, and establish the group relations and chirality preservation at group level.
2. Compute the native opcode conjugates `Φ O Φ⁻¹` under `trilatticeFockEquiv`, and test preservation of the gauge and chirality gradings.
3. Integrate the represented `gl(5)` action to the relevant `SU(5)` action and restrict to `S(U(3)×U(2))`, including the global quotient.
4. Construct explicit complex SIC projectors and prove pairwise trace overlaps and informational completeness.
5. Formalize the entropy Hessian/Taylor expansion and finite-`n` Stirling-limit theorem.
6. Set up differentiable field configurations and prove full Yang–Mills and Regge Euler–Lagrange equations from the actions.
7. Derive Lorentzian continuation and coupling relations from the specified re-entry dynamics rather than treating them as independent assumptions.

## Build

In a Lean 4 project with Mathlib available:

```bash
lake env lean UroboraeusMathematicalPhysics.lean
lake env lean UroboraeusGaugeRepresentations.lean
lake env lean Uroboraeus.lean
```

Both source modules contain no `sorry`, `admit`, or project-specific `axiom` declarations. The sources have not been run through a Lean kernel in this runtime; the commands above are the verification steps for the target Mathlib toolchain.

### 8. Spin(10) Lie algebra and its compatibility with the gauge action

The latest extension strengthens the previous Clifford-parity result in two stages.

**Full Clifford and `so(10)` layer (`UroboraeusMathematicalPhysics.lean`):**

- `majorana_clifford_relation` packages all ten Majorana generators into the single relation `{γₐ,γᵦ} = 2 δₐᵦ I`, including the mixed `X/Y` directions.
- `gammaXIndex` and `gammaYIndex` identify the first and second Majorana generators associated with each of the five fermionic modes.
- `createEnd_gamma_formula` and `annihilateEnd_gamma_formula` recover creation and annihilation from the Majorana pair.
- `spinBivector_eq_half_clifford_product` identifies `Σₐᵦ = (1/2)(γₐγᵦ - δₐᵦ I)`.
- `spinBivector_action_majorana` proves `[Σₐᵦ, γ꜀] = δᵦ꜀ γₐ - δₐ꜀ γᵦ`.
- `spinBivector_commutator` proves the `so(10)` bracket
  `[Σₐᵦ,Σ꜀ᵈ] = δᵦ꜀Σₐᵈ - δₐ꜀Σᵦᵈ - δᵦᵈΣₐ꜀ + δₐᵈΣᵦ꜀`.
- The already constructed finite Taylor approximants and finite ordered words commute with parity, and thus preserve the positive-chirality/even Fock sector. These approximants carry no unproved convergence or group-law claim.

**Gauge/Spin compatibility (`UroboraeusGaugeRepresentations.lean`):**

- `matrixUnit_clifford_expression` writes each `Eᵢⱼ = aᵢ†aⱼ` as a quadratic product of Majorana linear combinations.
- `matrixUnit_offdiagonal_spinBivector_span` explicitly writes every off-diagonal `gl(5)` matrix unit as a linear combination of four represented `so(10)` bivectors.
- The color generators satisfy the `A₂` Chevalley and Serre relations, the weak generators satisfy the `A₁` Chevalley relations, and the color and weak matrix-unit actions commute.
- Hypercharge is central on the block-diagonal action. The electric-charge operator is `Q = T₃ + Y`, its occupation-basis eigenvalues give the individual Weyl charges, and its commutators with the weak raising/lowering generators are `+W⁺` and `-W⁻`.

The exact compact Spin(10) group representation, integration of these Lie-algebra generators, a proof of the global `SU(5)` / Standard Model group quotient, and the native trilattice-to-Fock intertwiner remain open formalization targets. The present results are the concrete represented Lie-algebra bridge, not a claim that these group-level steps have already been completed.

### 9. Three-family flavor and noncommuting mass operators (`UroboraeusFlavor.lean`)

- The family space is the coefficient space `Fin 3 → ℂ`, with explicit basis vectors.
- A diagonal mass operator is represented as a `ℂ`-linear endomorphism with prescribed eigenvalue function `m : Fin 3 → ℂ`.
- An arbitrary family transition operator is represented by a linear endomorphism `T`; its transition coefficient from family `j` to family `i` is the `i`th coefficient of `T` applied to the `j`th basis vector.
- The mass-basis commutator has the exact component formula
  `([D_m,T] e_j)_i = (m_i - m_j) T_{ij}`.
- For distinct mass eigenvalues, the corresponding commutator entry is nonzero exactly when the off-diagonal transition coefficient is nonzero.
- Any nonzero off-diagonal transition between nondegenerate mass eigenspaces forces the mass operators not to commute.
- Conversely, if the mass operators commute, every transition between distinct mass eigenspaces vanishes.
- The existing three-family cyclic monodromy acts on family coefficient functions. A diagonal mass operator invariant under this cyclic action must have equal eigenvalues on all three families. Therefore a nondegenerate diagonal mass spectrum necessarily breaks the cyclic family symmetry.
- The one-generation gravitational-hypercharge, cubic-hypercharge, and mixed weak-hypercharge anomaly coefficients are defined explicitly and their cancellation is proved to persist under any natural number of identical generations. The three-generation chiral dimension is 48 and the total weak-doublet count is 12, hence even.
- This module formalizes the mass-basis commutator criterion and family-symmetry breaking. It does not yet derive the numerical CKM/PMNS parameters or the full Jarlskog trace factorization.

## Updated build order

```bash
lake env lean UroboraeusMathematicalPhysics.lean
lake env lean UroboraeusGaugeRepresentations.lean
lake env lean UroboraeusFlavor.lean
lake env lean Uroboraeus.lean
```

All current project source files were checked textually for `sorry`, `admit`, and project-specific `axiom` declarations. A Lean kernel check has not been run in this runtime.

## Next flavor targets

1. Prove the converse characterization that a family transition operator commutes with a nondegenerate diagonal mass operator exactly when it is diagonal in that mass basis.
2. Formalize the CP-odd invariant from the trace of the cube of the up/down mass commutator, and derive its mass-difference factorization.
3. Relate the family-cycle breaking terms to the `D₃` representation decomposition `1 ⊕ 2`.
4. Derive Yukawa constraints from the represented `3+2` interaction algebra rather than assigning family couplings independently.


### 10. Jarlskog trace identity and the D₃ singlet/doublet splitting (`UroboraeusJarlskog.lean`)

- Defines the three-family commutator entry in an up-sector mass eigenbasis as `(uᵢ-uⱼ) Bᵢⱼ`.
- Defines the trace of the commutator cube by its finite coordinate expansion `Σᵢⱼₖ Cᵢⱼ Cⱼₖ Cₖᵢ`.
- For Hermitian `B`, proves the exact three-cycle formula
  `Tr([Dᵤ,B]³) = 3 Δᵤ (B₀₁B₁₂B₂₀ - B̄₀₁B̄₁₂B̄₂₀)`,
  where `Δᵤ = (u₀-u₁)(u₁-u₂)(u₂-u₀)`.
- When the down-sector Vandermonde `Δ_d` is nonzero, defines the ordered-basis Jarlskog scalar
  `J = (B₀₁B₁₂B₂₀ - B̄₀₁B̄₁₂B̄₂₀)/(2 i Δ_d)`
  and proves the exact factorization
  `Tr([Dᵤ,B]³) = 6 i J Δᵤ Δ_d`.
- Proves that a degeneracy in any pair of up-sector masses forces the commutator-cube trace to vanish.
- This is an exact basis-coordinate Jarlskog identity. The identification of this scalar with the usual CKM parameterization invariant still requires constructing `B = V D_d V†` from a unitary mixing matrix and fixing the chosen ordering convention.
- Defines the constant family mode and the sum-zero doublet projection. Every family vector decomposes exactly into these two components.
- Proves the constant component is invariant under both cyclic rotation and reflection, and that the sum-zero component is equivariant under both actions.
- Proves the sum-zero component is spanned by `e₀-e₁` and `e₁-e₂`, with unique coefficients. This gives an explicit `1 ⊕ 2` decomposition of the three-dimensional permutation representation.

## Updated build order

```bash
lake env lean UroboraeusMathematicalPhysics.lean
lake env lean UroboraeusGaugeRepresentations.lean
lake env lean UroboraeusFlavor.lean
lake env lean UroboraeusJarlskog.lean
lake env lean Uroboraeus.lean
```

### 11. Explicit CKM parameterization (`UroboraeusCKM.lean`)

- Defines a parameter structure containing the three real sine/cosine pairs, a unit complex CP phase, and a real `sinDelta` constrained by `phase - star phase = 2 i sinDelta`.
- Defines the standard three-family PDG CKM matrix in the `0,1,2` family convention.
- Computes all six independent row-pairing expressions explicitly and proves the three rows are orthonormal. This is the entrywise identity `V Vᴴ = I`.
- Defines the quartet `Vud Vcs conj(Vus) conj(Vcd)` and proves it is invariant under independent unitary row and column rephasings.
- Proves the parameterization identity
  `J_CKM = c12 s12 c23 s23 c13^2 s13 sinDelta`.
- Proves the resulting invariant is real and vanishes whenever its scalar product of angle/phase factors vanishes.
- The construction is algebraic: the trigonometric unit-circle relations and the unit-phase/imaginary-part relation are explicit structure fields. A convenience constructor from angles using `Real.sin`, `Real.cos`, and `Complex.exp` remains separate.
- This module connects the explicit CKM parameterization to the Jarlskog quartet. The subsequent `UroboraeusMassMixing` module now instantiates `B = V D_d Vᴴ` and proves the trace-normalized spectral-cycle invariant equals this quartet invariant when the down-sector Vandermonde is nonzero.

Updated build order:

```bash
lake env lean UroboraeusMathematicalPhysics.lean
lake env lean UroboraeusGaugeRepresentations.lean
lake env lean UroboraeusFlavor.lean
lake env lean UroboraeusJarlskog.lean
lake env lean UroboraeusCKM.lean
lake env lean Uroboraeus.lean
```
- Adds the exact nonvanishing criterion: the CKM CP-odd invariant is nonzero if and only if `c12 * s12 * c23 * s23 * c13^2 * s13 * sinDelta` is nonzero. Thus every vanishing-angle or vanishing-phase case is covered by one algebraic equivalence.

### 12. CKM-generated spectral mass operator (`UroboraeusMassMixing.lean`)

The next layer instantiates the down-sector Hermitian mass-squared operator
from the explicit CKM matrix:

```text
Bᵢⱼ = Σₖ Vᵢₖ dₖ conj(Vⱼₖ) = (V diag(d) Vᴴ)ᵢⱼ.
```

The module formalizes:

- `spectralConjugate` and `downMassOperator` as finite coordinate definitions of
  `V diag(d) Vᴴ`.
- Hermiticity of the spectral conjugate for real eigenvalues, and hence of the
  CKM-generated down-mass operator.
- Covariance under row rephasing: `B ↦ L B Lᴴ`.
- Cancellation of column rephasing inside the spectral sum when the right
  phases have unit modulus.
- Invariance of the oriented and reverse-oriented three-cycles, and hence of
  the cycle-defined Jarlskog scalar, under independent unitary row/column
  rephasings.
- The exact commutator-cube factorization for the concrete CKM-generated
  Hermitian down-mass operator, using the previously proved general
  three-family cycle theorem.

The file proves the final CKM-to-spectral identity rather than postulating it:

- `downMassOperator_cycle_skew_formula` proves that the skew three-cycle of
  `V diag(d) Vᴴ` is the CKM angle/phase coefficient times the down-mass
  Vandermonde and the phase-skew factor.
- `downSectorJarlskog_eq_ckm` proves that, when the down-sector Vandermonde is
  nonzero, the spectral-cycle invariant is exactly `jarlskogCKM p`.
- `downMassOperator_ckm_trace_factorization` substitutes that identity into
  the already proved mass-commutator-cube formula, obtaining
  `Tr([Dᵤ,B]³) = 6 i J_CKM Δᵤ Δ_d` for the explicit spectral mass operator.
- `ckmSpectralBridge_holds` discharges the named proposition
  `CKMSpectralBridge` under the same nondegeneracy hypothesis.

The proof is encoded by finite three-family expansion of the explicit CKM
entries, using the angle normalization identities and unit-modulus phase
identity. It does not require an added axiom or an appeal to a numerical fit.

Updated build order:

```bash
lake env lean UroboraeusMathematicalPhysics.lean
lake env lean UroboraeusGaugeRepresentations.lean
lake env lean UroboraeusFlavor.lean
lake env lean UroboraeusJarlskog.lean
lake env lean UroboraeusCKM.lean
lake env lean UroboraeusMassMixing.lean
lake env lean Uroboraeus.lean
```

## Next flavor/physics extensions after the CKM spectral bridge

1. Prove column orthonormality `Vᴴ V = I` for the explicit CKM matrix and
   establish that the columns are eigenvectors of `B = V diag(d) Vᴴ` with
   eigenvalues `d₀,d₁,d₂`.
2. Prove positivity of the down mass-squared operator when `dᵢ ≥ 0` by writing
   its quadratic form as a sum of nonnegative spectral contributions.
3. Duplicate the spectral construction for the PMNS matrix and formalize the
   corresponding leptonic Jarlskog invariant.
4. Connect the family-space Yukawa endomorphisms to the six invariant
   `gl(3) ⊕ gl(2)` matter sectors, rather than treating their coefficients as
   independent parameters.

### 13. Spectral diagonalization and mass positivity (`UroboraeusSpectral.lean`)

The new spectral layer makes the matrix meaning of `V diag(d) Vᴴ` explicit.

- `ColumnOrthonormal V` records right-unitarity as the three-column orthonormality identity `Vᴴ V = I`.
- `spectral_apply_regroup` regroups the matrix-vector product of `V diag(d) Vᴴ` against a column of `V` into the column inner products.
- `spectralConjugate_column_eigenvector` proves that, under `ColumnOrthonormal V`, column `j` is an eigenvector with eigenvalue `d j`.
- `orthonormal_columns_linear_independent` proves independence of the three columns from their orthonormality.
- `spectral_quadratic_form_factorization` proves the exact Gram factorization of the quadratic form, without assuming unitarity.
- `spectralConjugate_positive_semidefinite` proves positive semidefiniteness whenever each real spectral weight is nonnegative. The proof is a sum of nonnegative weights times squared complex moduli.
- `ckm_downMassOperator_positive_semidefinite` applies that result to the CKM-generated mass operator.
- `ckm_downMassOperator_column_eigenvector` specializes the eigenvector theorem to CKM, with right-unitarity supplied as an explicit hypothesis.

**Important distinction:** `UroboraeusCKM.matrix_isUnitary` currently proves row orthonormality (`V Vᴴ = I`). The spectral eigenvector theorem needs column orthonormality (`Vᴴ V = I`). The new file does not silently identify these statements: the concrete column-orthonormality theorem for the parameterized CKM matrix remains a specific proof obligation. Positivity does not have this dependency.

### 14. Leptonic mixing (`UroboraeusPMNS.lean`)

- Introduces an independent PMNS parameter tuple (using the same algebraic three-angle/one-Dirac-phase parameter structure as the CKM parameterization).
- Defines the standard Dirac PMNS matrix, quartet, and leptonic Jarlskog invariant.
- Defines the neutrino mass-squared operator `U diag(mν) Uᴴ`.
- Proves its Hermiticity and positive semidefiniteness for nonnegative neutrino mass-squared weights.
- Proves its column-eigenvector equation under the explicit column-orthonormality hypothesis.
- Proves that the cycle-defined leptonic Jarlskog invariant equals the PMNS quartet/angle-phase invariant when the neutrino mass-squared Vandermonde is nonzero.
- Proves the leptonic mass-commutator-cube factorization and its vanishing under charged-lepton mass degeneracy.
- Majorana phases are not included: this module formalizes the Dirac mixing matrix relevant to the oscillation Jarlskog invariant.

### Updated complete build order

```bash
lake env lean UroboraeusMathematicalPhysics.lean
lake env lean UroboraeusGaugeRepresentations.lean
lake env lean UroboraeusFlavor.lean
lake env lean UroboraeusJarlskog.lean
lake env lean UroboraeusCKM.lean
lake env lean UroboraeusMassMixing.lean
lake env lean UroboraeusSpectral.lean
lake env lean UroboraeusPMNS.lean
lake env lean Uroboraeus.lean
```

The top-level `Uroboraeus.lean` now imports `UroboraeusPMNS`, transitively including the CKM, mass-mixing, spectral, gauge-representation, and native mathematical-physics modules. The present runtime still has no `lean` or `lake` executable; source-level checks are not a substitute for kernel compilation.


### 15. Two-sided unitarity and complete CKM/PMNS spectral bases

The explicit CKM parameterization now has both independent orthogonality
calculations rather than relying on a general square-matrix theorem:

- `columnPairing` defines the entries of `Vᴴ V` as three-term column inner
  products.
- `matrix_columnPairing_00`, `_01`, `_02`, `_11`, `_12`, and `_22` give all
  six independent expansions. Their off-diagonal terms factor into the
  angle-normalization identities, and the diagonal terms reduce to one.
- `matrix_hasOrthonormalColumns` proves `Vᴴ V = I` entrywise.
- `matrix_biunitary` packages the existing row orthonormality theorem and the
  new column orthonormality theorem.

The spectral layer now promotes the conditional spectral results to the
explicit CKM and PMNS matrices:

- `ckm_matrix_columns_orthonormal` transports the CKM column calculation to
  the `ColumnOrthonormal` predicate used by the spectral module.
- `ckm_downMassOperator_column_eigenvector_unconditional` proves every CKM
  column is an eigenvector of `V diag(d) Vᴴ`, with eigenvalue `d j`, with no
  residual unitarity hypothesis.
- `applyMatrix_spectralAmplitude_reconstructs` proves the exact finite
  expansion `V (Vᴴ x) = x` from row orthonormality.
- `orthonormal_columns_coordinates_unique` proves uniqueness of coefficient
  vectors in the column expansion.
- `ckm_matrix_coordinates_reconstruct` and
  `ckm_matrix_coordinates_unique` specialize existence and uniqueness to CKM.
- `spectralConjugate_trace_column_norms` expresses the trace as the weighted
  sum of column norms, and `spectralConjugate_trace` reduces it to
  `d 0 + d 1 + d 2` under column orthonormality.
- `ckm_downMassOperator_trace` gives the concrete CKM mass-operator trace.
- The PMNS module now has corresponding column orthonormality, unconditional
  eigenvector, complete-coordinate reconstruction/uniqueness, diagonal-action,
  and `neutrinoMassSquaredOperator_trace` theorems.

The CKM and PMNS mass operators are therefore diagonalized by their explicitly
parameterized columns, and those columns form complete coordinate systems.
The trace invariant is also identified with the sum of the three spectral
weights. A determinant/characteristic-polynomial derivation and Yukawa-coupling
constraints from the native Uroboraeus transition algebra remain subsequent
targets.

Updated build order:

```bash
lake env lean UroboraeusMathematicalPhysics.lean
lake env lean UroboraeusGaugeRepresentations.lean
lake env lean UroboraeusFlavor.lean
lake env lean UroboraeusJarlskog.lean
lake env lean UroboraeusCKM.lean
lake env lean UroboraeusMassMixing.lean
lake env lean UroboraeusSpectral.lean
lake env lean UroboraeusPMNS.lean
lake env lean Uroboraeus.lean
```

The runtime used for this extension has no `lean` or `lake` executable. These
proof terms have been source-audited but have not been kernel-checked here.

### 12. Actual mass-operator spectral invariants (`UroboraeusSpectralInvariants.lean`)

This extension uses Mathlib matrices and unitary conjugation to formalize the
standard invariants of the concrete operator `B = V * diagonal d * Vᴴ`.

- `rowOrthonormal_matrix_identity` turns the explicit row-pairing theorem into
  `V * Vᴴ = 1` as a matrix equality.
- `columnOrthonormal_matrix_identity` turns the explicit column-pairing
  theorem into `Vᴴ * V = 1`.
- `unitaryMatrix` packages the represented mixing matrix as an element of the
  matrix unit group, with inverse its conjugate transpose.
- `spectralConjugate_eq_matrixProduct` identifies the existing entrywise
  `spectralConjugate` definition with the actual matrix product
  `V * diagonal d * Vᴴ`.
- `spectralConjugate_determinant` proves that the determinant of the mass
  operator is the product of its three spectral values using
  `Matrix.det_units_conj` and `Matrix.det_diagonal`.
- `spectralConjugate_charpoly` proves that the actual matrix characteristic
  polynomial is the product of the three spectral linear factors using
  `Matrix.charpoly_units_conj` and `Matrix.charpoly_diagonal`.
- `spectralConjugate_square_eq` proves that squaring the mass operator squares
  its diagonal spectral weights.
- `spectralConjugate_trace_square` proves that the trace of the square is the
  second power sum.
- `newton_first`, `newton_second`, and `newton_third` establish the three
  Newton identities for the spectral power sums and elementary symmetric
  functions.
- `spectralCharacteristicPolynomial_expansion` expands the characteristic
  polynomial into its elementary symmetric coefficients.
- CKM- and PMNS-specific theorems provide determinant, characteristic
  polynomial, and trace-square identities for the down-quark and neutrino
  mass operators.

The determinant and characteristic-polynomial statements require both row
and column orthonormality; the trace-square identity requires column
orthonormality.  The explicit CKM parameterization has both identities proved
in `UroboraeusCKM.lean`, and the PMNS matrix reuses that parameterized matrix
with independent parameter data.

The current runtime does not provide a Lean/Lake executable, so these new
proof terms have not been kernel-checked here.  Run the full build sequence in
the README against the target Mathlib toolchain.

### 16. Spin(10) Yukawa family-selection rules (`UroboraeusYukawa.lean`)

This module formalizes the family-index consequences explicitly stated in
section 92.1 of `FullDerivation.md`:

- `10` and `126` spinor-bilinear channels carry symmetric family coupling
  matrices;
- `120` carries an alternating family coupling matrix.

The arbitrary-family-matrix decomposition is explicit and unique:

\[
Y=\frac{Y+Y^T}{2}+\frac{Y-Y^T}{2}.
\]

The first term is symmetric and the second alternating.  The module proves
both projections have the required exchange symmetry, their sum is the
original matrix, and the decomposition is unique.  It also characterizes
symmetric matrices as the kernel of the alternating projection and alternating
matrices as the kernel of the symmetric projection.

`ThreeFamilyYukawaChannels` contains the three matrices and their symmetry
proofs. `assembleFamilyYukawa` is a weighted sum with weights kept as explicit
parameters. Theorems identify its symmetric projection with the weighted
`10` and `126` contributions and its alternating projection with the weighted
`120` contribution. Consequently, setting the `120` weight to zero gives a
symmetric assembled matrix; setting both symmetric-channel weights to zero
gives an alternating assembled matrix.

The file proves six upper-triangle coordinates determine a symmetric `3 × 3`
family matrix and three strict upper-triangle coordinates determine an
alternating one. It also proves the dimension arithmetic

\[
16^2=\frac{16\cdot17}{2}+\frac{16\cdot15}{2}=10+120+126.
\]

This is recorded as dimension consistency, not as a substitute for a
Spin(10)-equivariant proof of `16 ⊗ 16 = 10_s ⊕ 120_a ⊕ 126_s`.

**What this does not derive:** the source explicitly states that numerical
Yukawa entries remain to be derived from the native transition algebra. It
also states that the opcode vocabulary plus the Frobenius round-trip identity
alone does not determine every opcode's statewise transition matrix. For that
reason no numerical coupling entries, Clebsch coefficients, Higgs VEVs, or
mass predictions are inserted here. The doublet–triplet splitting mechanism
also remains a separate dynamical target.

The top-level `Uroboraeus.lean` now imports `UroboraeusYukawa`, which imports
`UroboraeusSpectralInvariants` and therefore the previous development.
Updated build sequence:

```bash
lake env lean UroboraeusMathematicalPhysics.lean
lake env lean UroboraeusGaugeRepresentations.lean
lake env lean UroboraeusFlavor.lean
lake env lean UroboraeusJarlskog.lean
lake env lean UroboraeusCKM.lean
lake env lean UroboraeusMassMixing.lean
lake env lean UroboraeusSpectral.lean
lake env lean UroboraeusPMNS.lean
lake env lean UroboraeusSpectralInvariants.lean
lake env lean UroboraeusYukawa.lean
lake env lean Uroboraeus.lean
```

The current execution environment has no `lean` or `lake` executable and no
network resolution for obtaining one. The new declarations have been source-
audited but have not been kernel-checked here.

# Immediate Yukawa-matrix construction (`UroboraeusYukawaMatrices.lean`)

This iteration adds the explicit four-sector Yukawa matrices.

* `SymmetricCoefficients` and `symmetricMatrix` construct all six independent
  entries of a symmetric `3 × 3` family tensor.
* `AlternatingCoefficients` and `alternatingMatrix` construct all three
  independent entries of an alternating family tensor.
* `Spin10FamilyData` packages the symmetric `10`, alternating `120`, and
  symmetric `126` family tensors.
* `FourSectorYukawaData` and `SectorWeights` construct the four matrices
  `Yu`, `Yd`, `Ye`, and `Ynu` as sector-specific weighted sums of those same
  channel tensors.  Entrywise expansion theorems are provided for all four.
* `Mu`, `Md`, `Me`, and `Mnu` implement the VEV scaling `v_f / √2`.
* `Hu`, `Hd`, `He`, and `Hnu` are the explicit `Y_f Y_fᴴ` matrices; their
  Hermiticity is proved.

The D₃-restricted construction is also explicit.  `d3InvariantCore` is
`y₁ P₁ + y₂ P₂`, with `P₁ = J/3` and `P₂ = I - J/3`.  Its singlet eigenvalue
is `y₁`; its doublet eigenvalue is `y₂` on two independent sum-zero vectors.
`branchGenerator` is the alternating cyclic direction `R - R²`; it is fixed
by the cyclic action and negated by the exceptional reflection.

`D3Spin10FamilyParameters` and `d3Spin10FamilyData` specialize all three
Spin(10) channels to this core and branch direction.  For each sector `f`,
`d3SectorYukawa_eq_circulant` proves the concrete matrix

`Y_f = [[a_f,c_f,b_f],[b_f,a_f,c_f],[c_f,b_f,a_f]]`,

with

`a_f = (s_f + 2 d_f)/3`,
`b_f = (s_f - d_f)/3 + k_f`,
`c_f = (s_f - d_f)/3 - k_f`,

where

`s_f = g_(f,10) s_10 + g_(f,126) s_126`,
`d_f = g_(f,10) d_10 + g_(f,126) d_126`,
`k_f = g_(f,120) k_120`.

The four corresponding theorems are `YuD3_eq_circulant`,
`YdD3_eq_circulant`, `YeD3_eq_circulant`, and `YnuD3_eq_circulant`.
The reflection theorem `cyclicYukawaTexture_reflection` flips `k_f`;
`cyclicYukawaTexture_isD3Invariant_iff` proves full D₃ invariance exactly
when the branch-odd coefficient vanishes.

`FamilyTextureParameters` then adds six explicit transverse directions to
the three cyclic coordinates.  The theorems
`coordinatesOfFamilyMatrix_reconstructs`,
`coordinatesOfFamilyMatrix_texture`, and
`familyTextureMatrix_injective` establish a unique nine-coordinate
parameterization of every complex `3 × 3` family matrix.

The source-derived structural matrices and the sector assembly are now
formalized.  Numerical family couplings and the effective sector weights
remain symbolic until the complete statewise IMASM opcode transition action
is supplied; the source itself identifies that as the input needed to derive
them rather than choose them freely.

## Direct four-sector Yukawa matrices: full nine-entry expansion

`UroboraeusYukawaMatrices.lean` now defines `ExplicitSectorMatrixEntries`,
`explicitSectorMatrixEntries`, and `matrixFromExplicitSectorEntries`.
The theorem `sectorYukawa_eq_explicitMatrix` proves that the weighted Spin(10)
channel sum is exactly the concrete nine-entry matrix.  Its four specializations
are `Yu_eq_explicitMatrix`, `Yd_eq_explicitMatrix`, `Ye_eq_explicitMatrix`,
and `Ynu_eq_explicitMatrix`.

For each sector `f`, write `g10`, `g120`, `g126` for its weights; write `sij`
for the symmetric `10` entries, `aij` for the alternating `120` entries,
and `tij` for the symmetric `126` entries.  The proved matrix is

```text
[[g10*s00 + g126*t00, g10*s01 + g120*a01 + g126*t01,
                           g10*s02 + g120*a02 + g126*t02],
 [g10*s01 - g120*a01 + g126*t01, g10*s11 + g126*t11,
                           g10*s12 + g120*a12 + g126*t12],
 [g10*s02 - g120*a02 + g126*t02,
                           g10*s12 - g120*a12 + g126*t12,
                           g10*s22 + g126*t22]].
```

`sectorYukawa_symmetricPart` and `sectorYukawa_alternatingPart` prove the
channel-by-channel symmetric/alternating projection formulas.
`sectorYukawa_symmetric_of_120_weight_zero` and
`sectorYukawa_symmetric_iff_120_weight_zero` give the exact condition for a
sector matrix to be symmetric.  `sectorMassMatrix_explicit` applies the
sector's electroweak VEV factor to the full entry matrix.

This is the actual symbolic four-sector Yukawa matrix construction, not just
a symmetry-classification statement.  All 36 entries across `Yu`, `Yd`,
`Ye`, and `Ynu` are determined as explicit formulas in the 15 channel-tensor
coefficients and 12 sector weights.  They remain symbolic until the full
statewise IMASM transition data determine those inputs.

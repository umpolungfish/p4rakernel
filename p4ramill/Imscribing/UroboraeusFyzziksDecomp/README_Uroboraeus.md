# Uroboraeus Lean 4 mathematical-physics project

The canonical spelling is **Uroboraeus** and is used exactly in the module names, namespaces, and package documentation.

## Modules

- `UroboraeusMathematicalPhysics.lean` — finite carrier, classical mechanics, Lorentzian filtration geometry, gauge and Regge identities, SIC Gram reconstruction, tensor-refinement thermodynamics, explicit five-mode Fock space, CAR and Clifford parity, and the represented `so(10)` bivector relations.
- `UroboraeusGaugeRepresentations.lean` — represented `gl(5)` matrix-unit commutator, block-diagonal `gl(3) ⊕ gl(2)` invariant weight submodules, the `3+2` occupation branching, hypercharge/electric charge, and Chevalley/Serre relations.
- `UroboraeusFlavor.lean` — three-family mass-basis commutator entries, the relation between off-diagonal transitions and noncommuting mass operators, cyclic-symmetry breaking by a nondegenerate diagonal mass spectrum, and generation-wise anomaly cancellation.
- `Uroboraeus.lean` — top-level import for the complete development.

## Mathematical content of the flavor extension

For a diagonal mass operator `Dₘ` with eigenvalues `m i` and an arbitrary family transition endomorphism `T`, the new theorem proves

```text
([Dₘ,T] eⱼ)ᵢ = (mᵢ - mⱼ) Tᵢⱼ.
```

Thus, between distinct mass eigenspaces, a transition is present exactly when the corresponding commutator entry is nonzero. A diagonal operator invariant under the cyclic three-family monodromy has all three eigenvalues equal; a nondegenerate mass spectrum therefore breaks the cyclic symmetry.

The anomaly extension proves that the explicitly defined one-generation gravitational-hypercharge, cubic-hypercharge, and mixed weak-hypercharge sums remain zero after multiplication by any natural number of identical generations.

## Build

In a Lean 4 project with Mathlib configured, run:

```bash
lake env lean UroboraeusMathematicalPhysics.lean
lake env lean UroboraeusGaugeRepresentations.lean
lake env lean UroboraeusFlavor.lean
lake env lean Uroboraeus.lean
```

The source files contain no `sorry`, `admit`, or project-specific `axiom` declarations. The Lean kernel has not been run in the current runtime. See `Uroboraeus_FORMALIZATION_STATUS.md` for the theorem inventory and open targets.

## Important scope distinction

The project currently has concrete represented Clifford and gauge Lie algebras, explicit invariant matter subspaces, and finite-dimensional flavor commutator results. It does not yet claim a group-level Spin(10) integration, the global Standard Model quotient, a native trilattice-to-gauge intertwiner, explicit SIC projectors, numerical Yukawa fits, or fully derived continuum Yang-Mills/Regge equations.


## Three-family Jarlskog identity and D₃ splitting

`UroboraeusJarlskog.lean` imports the flavor layer and formalizes the exact
coordinate expansion of the cubic mass-commutator trace. For a Hermitian
three-family operator `B`, it proves

`Tr([Dᵤ,B]^3) = 3 Δᵤ (B₀₁ B₁₂ B₂₀ - star(B₀₁) star(B₁₂) star(B₂₀))`.

When the down-sector mass Vandermonde is nonzero, the module defines the
ordered-basis Jarlskog scalar and proves the corresponding `6 i J Δᵤ Δ_d`
factorization. A degeneracy in any up-sector pair forces the cubic trace to
vanish. The later `UroboraeusCKM` and `UroboraeusMassMixing` modules now close
the CKM angle/phase identification for the explicitly constructed spectral
operator `V diag(d) Vᴴ`, when the down-sector mass Vandermonde is nonzero.

The module also constructs the explicit family singlet and sum-zero doublet
projections, proves their reconstruction identity and cyclic/reflection
equivariance, and gives unique coordinates in the two difference vectors
`e₀-e₁` and `e₁-e₂`.

Build order:

```bash
lake env lean UroboraeusMathematicalPhysics.lean
lake env lean UroboraeusGaugeRepresentations.lean
lake env lean UroboraeusFlavor.lean
lake env lean UroboraeusJarlskog.lean
lake env lean Uroboraeus.lean
```

## Explicit CKM parameterization (`UroboraeusCKM.lean`)

The CKM extension gives the standard PDG three-family matrix in coordinates
`0,1,2`, using real angle data `c12,s12,c23,s23,c13,s13` and a unit complex
phase `phase`.  The phase's imaginary part is recorded by
`phase - star phase = 2 * I * sinDelta`, so when `phase = exp (I * δ)` the
parameter `sinDelta` is `sin δ`.

The file proves the three rows are orthonormal, which is the entrywise
identity `V * Vᴴ = 1`.  It defines the rephasing-invariant quartet
`Vud * Vcs * conj(Vus) * conj(Vcd)`, proves invariance under independent unitary
row and column phase changes, and derives

```text
J_CKM = c12 * s12 * c23 * s23 * c13^2 * s13 * sinDelta.
```

It also proves that the parameterized invariant is real and vanishes whenever
any of its angle/phase factors vanish.  The parameterization is algebraic:
the trigonometric unit-circle identities are explicit fields in the parameter
structure, and the phase is a unit complex number with its imaginary part
specified.  A constructor directly from real angles using `Real.sin`,
`Real.cos`, and `Complex.exp` remains a separate convenience theorem.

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

The flavor invariant also satisfies the exact nonvanishing criterion: it is
nonzero if and only if the full product
`c12 * s12 * c23 * s23 * c13^2 * s13 * sinDelta` is nonzero.  This isolates
all angle/phase degeneracies responsible for vanishing CKM CP violation.

## CKM-generated spectral mass operator

`UroboraeusMassMixing.lean` defines the physical down-sector mass-squared
operator by the explicit coordinate formula

```text
Bᵢⱼ = Σₖ Vᵢₖ dₖ conj(Vⱼₖ).
```

It proves Hermiticity for real down-sector eigenvalues, covariance under row
rephasings, cancellation of unitary column rephasings, and invariance of the
three-cycle Jarlskog scalar. It then applies the established commutator-cube
identity to this concrete `V diag(d) Vᴴ` operator.

The module proves the spectral-cycle formula and, for nondegenerate
down-sector masses, proves `downSectorJarlskog_eq_ckm`: the cycle invariant
extracted from `V diag(d) Vᴴ` equals the explicit CKM quartet/angle-phase
invariant. It then derives the fully instantiated trace formula
`Tr([Dᵤ,B]³) = 6 i J_CKM Δᵤ Δ_d`. The hypothesis that the down-sector
Vandermonde is nonzero is required because the normalized cycle invariant is
defined by division by that Vandermonde. The complete build order is listed in
`Uroboraeus_FORMALIZATION_STATUS.md`.

## Spectral mass operators and positivity (`UroboraeusSpectral.lean`)

The spectral layer treats `V diag(d) Vᴴ` as a concrete family operator. Under
column orthonormality, it proves that the columns of `V` are eigenvectors with
prescribed eigenvalues. Independently of unitarity, it proves the quadratic
form factorization into a sum of weighted squared complex moduli, and hence
positive semidefiniteness for nonnegative real spectral weights.

The distinction between row and column orthonormality is retained and both
are now proved independently for the explicit CKM parameterization. The
spectral eigenvector theorem uses column orthonormality, while the positive
quadratic-form factorization itself does not require unitarity.

## Leptonic mixing (`UroboraeusPMNS.lean`)

The PMNS module provides an independent three-angle/one-Dirac-phase parameter
tuple, the standard Dirac mixing matrix, its quartet Jarlskog invariant, and
the neutrino mass-squared operator `U diag(mν) Uᴴ`. It proves Hermiticity,
positive semidefiniteness for nonnegative mass-squared eigenvalues, the
conditional column-eigenvector equation, the leptonic commutator-cube
factorization, and vanishing under charged-lepton degeneracy. Majorana phases
are intentionally outside this Dirac-oscillation module.

The top-level import is `Uroboraeus.lean`; it now imports the complete chain
through `UroboraeusYukawa.lean`.


## Two-sided unitarity and completed flavor spectral bases

The latest extension proves column orthonormality of the explicit CKM matrix
independently of its row-orthonormality theorem. Thus the parameterized CKM
matrix is biunitary. The proof expands all six independent entries of
`Vᴴ V` and reduces them using the three angle-normalization identities and the
unit complex phase relation.

The spectral module now proves:

- every CKM column is an eigenvector of the CKM-generated mass operator with
  its prescribed spectral weight;
- every family vector is reconstructed from its three CKM spectral
  coordinates, with uniqueness of those coordinates;
- the full action of `V D Vᴴ` is diagonal in the spectral coordinates `Vᴴ x`;
- the trace of the CKM-generated mass operator is the sum of its three
  spectral weights;
- the same column-unitarity, eigenvector, coordinate-reconstruction,
  coordinate-uniqueness, diagonal-action, and trace theorems hold for the
  PMNS construction.

The CKM and PMNS mass operators now have complete explicit eigenbases inside
this finite three-family formalization. Determinant and characteristic
polynomial identities, as well as the derivation of Yukawa coefficients from
the native Uroboraeus transition algebra, remain further targets.

Build the complete project with Mathlib using:

```bash
lake env lean Uroboraeus.lean
```

The present runtime does not include Lean/Lake, so the extension has not been
kernel-checked in this environment.

## Spectral invariants and Newton identities

`UroboraeusSpectralInvariants.lean` formalizes the characteristic polynomial,
determinant, and trace of the square of the actual family mass operator
`V * diagonal d * Vᴴ`.

The new matrix-level results are:

- `spectralConjugate_determinant`: the determinant is the product of the three
  spectral weights, proved using a unitary matrix inverse and determinant
  invariance under conjugation.
- `spectralConjugate_charpoly`: the characteristic polynomial is the product
  of the three linear spectral factors, using Mathlib's matrix characteristic
  polynomial and conjugation theorems.
- `spectralConjugate_square_eq`: the square of the represented operator is
  the same unitary conjugate with squared diagonal weights.
- `spectralConjugate_trace_square`: the trace of the squared mass operator is
  the second spectral power sum.
- `newton_first`, `newton_second`, and `newton_third`: the three-variable
  Newton identities relating power sums and elementary symmetric functions.
- The CKM and PMNS specializations provide determinant, characteristic
  polynomial, and trace-square results for the explicit quark and neutrino
  mass operators.

The characteristic polynomial and determinant statements are matrix-level
statements about the represented operators, not merely definitions of a
formal list of eigenvalues.  They use both row and column orthonormality of the
CKM/PMNS matrix.  The trace-square theorem uses column orthonormality through
the identity `Vᴴ * V = 1`.

Build order:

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
lake env lean Uroboraeus.lean
```

A Lean kernel run remains necessary to certify this source with the selected
Mathlib version.

## Spin(10) Yukawa family-selection rules (`UroboraeusYukawa.lean`)

The Yukawa module formalizes the family-index exchange rules stated for the
three spinor-bilinear channels in the Uroboraeus derivation:

- the `10` channel has a symmetric three-family matrix;
- the `120` channel has an alternating three-family matrix;
- the `126` channel has a symmetric three-family matrix.

For an arbitrary complex family matrix `Y`, the module defines

```lean
symmetricPart Y   = (Y + Yᵀ) / 2
alternatingPart Y = (Y - Yᵀ) / 2
```

entrywise, and proves that these parts sum to `Y`, have their stated exchange
symmetries, and are unique.  It also proves that the symmetric and alternating
parts respectively vanish exactly on alternating and symmetric matrices.

`ThreeFamilyYukawaChannels` packages one matrix per Spin(10) channel together
with its required exchange-symmetry proof.  `assembleFamilyYukawa` forms a
generic weighted sum, and its decomposition theorems show exactly that the
symmetric part comes from `10 ⊕ 126`, while the alternating part comes from
`120`.  The weights remain explicit parameters; no numerical Yukawa entries,
Clebsch coefficients, or Higgs vacuum expectation values are assigned.

The file proves that a symmetric three-family matrix is determined by its
six upper-triangle entries and that an alternating matrix is determined by
its three strict upper-triangle entries.  It also checks the spinor-square
dimension arithmetic `16 ⊗ 16 = 10 + 120 + 126`, with explicit care that
dimension accounting alone is not a proof of the Spin(10)-equivariant tensor
product decomposition.

The module is imported by the top-level `Uroboraeus.lean` file.  Its key
limitation is intentional and source-faithful: the document says numerical
Yukawa coefficients must be extracted from the actual IMASM opcode action;
the opcode semantics and Frobenius round-trip identity alone do not determine
those statewise transition matrices.

Build order now ends with:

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
lake env lean UroboraeusYukawaMatrices.lean
lake env lean Uroboraeus.lean
```

A full Lean/Lake kernel run is required against the project Mathlib toolchain.

## Explicit four-sector Yukawa matrices (`UroboraeusYukawaMatrices.lean`)

The Yukawa formalization now constructs the four actual `3 × 3` family
matrices, rather than stopping at abstract channel symmetries.

`SymmetricCoefficients` stores the six independent entries of a symmetric
family tensor, and `AlternatingCoefficients` stores the three independent
entries of an alternating family tensor.  The constructors
`symmetricMatrix` and `alternatingMatrix` produce the concrete matrices

```text
S = [[s00, s01, s02],       A = [[  0, a01, a02],
     [s01, s11, s12],            [-a01,   0, a12],
     [s02, s12, s22]]            [-a02,-a12,   0]]
```

`Spin10FamilyData` packages `Y^(10) = S10`, `Y^(120) = A120`, and
`Y^(126) = S126`.  `FourSectorYukawaData` combines these channel matrices with
sector-dependent effective Higgs projections.  The four matrices are the
actual definitions `Yu`, `Yd`, `Ye`, and `Ynu`; for each sector `f` their
entrywise formula is

```text
Y_f = g_(f,10) S10 + g_(f,120) A120 + g_(f,126) S126.
```

The Lean theorems `Yu_entry`, `Yd_entry`, `Ye_entry`, and `Ynu_entry` expose
these entries directly.  The four mass matrices `Mu`, `Md`, `Me`, and `Mnu`
are constructed as `v_f / √2` times their Yukawa matrices.  The associated
left-handed squared-mass operators `Hu`, `Hd`, `He`, and `Hnu` are constructed
as `Y_f Y_fᴴ`, with Hermiticity proved for each sector.

### Exact D₃ and cyclic texture

The source's singlet/doublet decomposition is implemented through the
projectors `singletProjector` and `doubletProjector`:

```text
P1 = J/3
P2 = I - J/3
Ycore = y1 P1 + y2 P2
```

Theorems prove its `D₃` invariance and the singlet/doublet eigenvalues
`y1` and `y2`, with two independent displayed doublet eigenvectors.  The
exceptional branch-exchange direction is represented by `branchGenerator =
R - R²`.  It is cyclically invariant, alternating, and odd under reflection.
The exact theorem `cyclicYukawaTexture_isD3Invariant_iff` states that the
cyclic texture `Ycore + κ (R - R²)` is fully `D₃` invariant exactly when
`κ = 0`; `cyclicYukawaTexture_reflection` proves the exceptional reflection
sends `κ` to `-κ`.

For the `D₃`-restricted Spin(10) channel data, the actual four matrices have
the explicit circulant forms

```text
Yu = [[a_u, c_u, b_u], [b_u, a_u, c_u], [c_u, b_u, a_u]]
Yd = [[a_d, c_d, b_d], [b_d, a_d, c_d], [c_d, b_d, a_d]]
Ye = [[a_e, c_e, b_e], [b_e, a_e, c_e], [c_e, b_e, a_e]]
Ynu=[[a_n, c_n, b_n], [b_n, a_n, c_n], [c_n, b_n, a_n]],
```

where, for any sector `f`,

```text
s_f = g_(f,10) s_10 + g_(f,126) s_126
d_f = g_(f,10) d_10 + g_(f,126) d_126
k_f = g_(f,120) k_120

a_f = (s_f + 2 d_f)/3
b_f = (s_f - d_f)/3 + k_f
c_f = (s_f - d_f)/3 - k_f.
```

These are the exact theorems `YuD3_eq_circulant`, `YdD3_eq_circulant`,
`YeD3_eq_circulant`, and `YnuD3_eq_circulant`.  The `10` and `126`
coefficients determine the symmetric singlet/doublet core; the `120`
coefficient supplies the orientation-sensitive alternating direction.

The module additionally proves that the square of `R - R²` is `-3 I` on
the sum-zero doublet plane.  Thus the Hermitian perturbation `i γ (R-R²)`
has squared action `3 γ²` there, which is the algebra behind the two
`±√3 γ` doublet shifts in the source's Hermitian family spectrum.

### Full nine-coordinate matrices

`FamilyTextureParameters` provides nine independent complex coordinates for
an arbitrary family matrix: two singlet/doublet core eigenvalues, one
branch-odd cyclic coordinate, and six transverse symmetry-breaking
coordinates.  `coordinatesOfFamilyMatrix_reconstructs` proves every complex
`3 × 3` matrix is reconstructed exactly, and
`coordinatesOfFamilyMatrix_texture` proves the coordinate extraction is a
left inverse.  `familyTextureMatrix_injective` proves uniqueness.

The new module is imported by the top-level `Uroboraeus.lean` file.  Build
order now ends with:

```bash
lake env lean UroboraeusYukawa.lean
lake env lean UroboraeusYukawaMatrices.lean
lake env lean Uroboraeus.lean
```

The numerical parameters `g_(f,r)`, the native transition-derived entries of
the channel tensors, and the Higgs projection coefficients remain symbolic.
This follows the source's explicit statement that the opcode vocabulary and
round-trip identity do not themselves provide the full statewise IMASM
transition matrices needed to calculate those coefficients.

### Fully expanded four-sector Yukawa matrices

The latest Yukawa-matrix layer now exposes all nine entries of each sector
without leaving the weighted channel assembly implicit.  The record
`ExplicitSectorMatrixEntries` stores the nine entries and
`matrixFromExplicitSectorEntries` turns that record into an actual `3 × 3`
complex matrix.  `explicitSectorMatrixEntries` computes those entries from
the six independent symmetric `10` coefficients, the three independent
alternating `120` coefficients, the six independent symmetric `126`
coefficients, and the three sector weights.

Writing the channel tensors as

```text
S10  = [[s00, s01, s02], [s01, s11, s12], [s02, s12, s22]]
A120 = [[  0, a01, a02], [-a01,   0, a12], [-a02,-a12,   0]]
S126 = [[t00, t01, t02], [t01, t11, t12], [t02, t12, t22]],
```

and the sector weights as `g10`, `g120`, `g126`, the exact general sector
matrix is

```text
Y_f = [[g10*s00 + g126*t00,
        g10*s01 + g120*a01 + g126*t01,
        g10*s02 + g120*a02 + g126*t02],
       [g10*s01 - g120*a01 + g126*t01,
        g10*s11 + g126*t11,
        g10*s12 + g120*a12 + g126*t12],
       [g10*s02 - g120*a02 + g126*t02,
        g10*s12 - g120*a12 + g126*t12,
        g10*s22 + g126*t22]].
```

This formula applies independently to `Yu`, `Yd`, `Ye`, and `Ynu` by using
the corresponding fields of `FourSectorWeights`.  The theorems
`Yu_eq_explicitMatrix`, `Yd_eq_explicitMatrix`, `Ye_eq_explicitMatrix`, and
`Ynu_eq_explicitMatrix` identify each defined sector matrix with its literal
nine-entry matrix.  `sectorYukawa_symmetricPart` and
`sectorYukawa_alternatingPart` separately prove that the symmetric projection
comes only from the `10` and `126` channels and the alternating projection
comes only from the `120` channel.  In particular,
`sectorYukawa_symmetric_iff_120_weight_zero` proves that a nonzero native
`120` tensor makes the full sector matrix symmetric exactly when its sector
weight is zero.

The electroweak-scaled mass matrix is the same nine-entry matrix multiplied
by `v_f / √2`; `sectorMassMatrix_explicit` records that identity.  The
numerical values of the tensor entries and sector weights remain symbolic
because the statewise native transition matrix needed to calculate them is
not specified in the source material.

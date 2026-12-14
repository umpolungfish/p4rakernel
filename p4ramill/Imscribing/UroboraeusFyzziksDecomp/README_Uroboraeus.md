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

- `UroboraeusElectroweakBreaking.lean`: electroweak Higgs sector.
  Completed-square potential with unique vacuum density and nonzero VEV;
  Goldstone counting (3 broken generators eaten as longitudinal
  polarizations); `MW = gv/2`, `MZ = sqrt(g^2+g'^2) v/2`, `MZ^2 = MW^2 +
  (g'v/2)^2`, `MZ = MW / cos(theta_W)`, massless photon; neutral vacuum
  direction (`Q = T3 + Y`); vanishing fermion masses at zero VEV and
  VEV-quadratic squared-mass scaling into `Hu/Hd/He/Hnu`.

- `UroboraeusMuonDecay.lean`: muon decay. Michel spectrum normalization,
  moments `7/10`, `8/15`, variance `13/300`, CDF `2t^3 - t^4`; Fermi
  `m^5` width and lifetime; survival law and truncated mean decay time
  by FTC; charge/flavor conservation; `g-2` sectors; Pauli bridge
  commutator witness.

- `UroboraeusQCD.lean`: QCD. Three colors, Gell-Mann generators
  (traceless, `Tr((lambda3)^2)=2`, nonzero `[lambda1,lambda3]`);
  Cornell confinement potential strictly increasing and unbounded;
  one-loop running coupling with `beta0 = 11 - 2nf/3` and asymptotic
  freedom; triality, meson singlet, `3*3 = 1+8`, Levi-Civita baryon
  singlet.

- `UroboraeusElectroweakPhaseTransition.lean`: electroweak phase
  transition. Thermal mass `mu_eff(T)=mu+cT^2`, cubic-barrier thermal
  potential in density variable, spinodal factorization, degenerate
  minima at `Tc^2=-mu/(c-E^2/(4lam))`, thermal `mu o delta=id` round
  trip, positive barrier between distinct vacua, broken vacuum wins
  below `Tc`, symmetric vacuum restored above `Tc`, sphaleron
  suppression `Tc^2/T^2<1`, and critical-VEV squared-mass broadcast
  to all four fermion sectors.

- `UroboraeusTopDecay.lean`: top quark decay. Kaellen two-body
  kinematics with four-factor threshold factorization, positive
  rest-frame momentum; width `G_F mt^3/(8 pi sqrt2) |Vtb|^2
  (1-r)^2(1+2r)` positive in the open channel; PHI_C width/mass
  round trips; CKM-row unitarity composition and `b`-channel
  dominance; pre-hadronization lifetime `tau < 1/Lambda` when
  `Gamma > Lambda`; rational charge stitching
  `2/3 = -1/3 + 1 + 0`; TEMPD2 two-step decay-chain descent.

- `UroboraeusVacuumStability.lean`: Higgs vacuum stability.
  Running quartic `lam0 + beta t`, unique instability log-scale
  `t* = -lam0/beta`, Coleman-Weinberg effective potential
  crossing zero at `phi* = exp(t*)`, deeper-vacuum existence and
  unbounded-below in the beta<0 metastable regime, and absolute
  stability for beta >= 0.

- `UroboraeusMuonG2.lean`: muon anomalous magnetic moment.
  Schwinger-headed TEMPD2 loop-scale descent; four-sector
  (QED/EW/HVP/HLbL) stitch summing to 116591810 x 10^-11 and
  regroup invariance; QED dominance; the HVP uncertainty moat
  in linear and quadrature budgets; representative experimental
  gap 249 crossing the theory interval above five combined
  sigma; BRIDGE_COMM commutator witness.

- `UroboraeusLatticeHVP.lean`: lattice QCD HVP. BMW value
  7075(55) against the dispersive 6845.5(40): separation 229.5,
  disjoint uncertainty intervals, 3-to-4 combined-sigma
  separation; STITCH_3 recomputed prediction 116592039.5 with
  sector round trip; experiment-implied HVP 7094.5 landing
  inside the lattice interval; residual gap collapsed to 19.5.

- `UroboraeusMuonG2Experiment.lean`: the muon g-2 experiment.
  CERN-BNL-Fermilab generation descent 7200-540-127 ppb with
  two-step composition; Fermilab 2025 final value gap 260.5
  over the SM prediction with PHI_C round trip; tension
  between two and 2.2 combined sigma (legacy five-sigma
  reading); dispersive theory interval disjoint below the
  experimental interval while the lattice prediction lands
  inside it, 31 below central.

- `UroboraeusMuonG2Anomaly.lean`: the muon g-2 anomaly.
  Three-way ordering dispersive-lattice-experiment with
  telescoping gaps 229.5 + 31 = 260.5; ETERNAL_FIXEDPOINT
  non-recovery under lattice iteration by induction;
  MOAT_CROSS witness 6950 between the disjoint HVP intervals;
  MOAT_BRIDGE_TYPE split (dispersive value below the
  experimental interval, lattice value inside it);
  INFINITE_STITCH telescoping of n generation legs.

- `UroboraeusDarkPhotonG2.lean`: dark photon bridge to muon
  g-2. Parameter window (mass 10-200 MeV, coupling 10^-4 to
  10^-3) enforced structurally; positive one-loop contribution
  quadratic in coupling and mass-suppressed, endpoints 10.42
  and 1042 straddling the gap; representative point (100 MeV,
  1/2000) contributes exactly 260.5, landing the augmented
  prediction on the experimental central value with zero
  residual.

- `UroboraeusStandardModel.lean`: the assembly audit over
  all preceding modules. The 17-particle census (12 fermions,
  4 gauge-boson types, Higgs) against 12 gauge generators
  (8 SU(3) + 4 electroweak); the one-generation anomaly
  cancellation audit and the 16/48 matter counts;
  confinement monotonicity and unboundedness with one-loop
  asymptotic freedom; nonzero VEV with VEV-quadratic
  mass-squared scaling in all four sectors; TEMPD2 two-step
  loop descent, SEQAX generation descent and three-way
  ordering, the MOAT_BRIDGE_TYPE split, and the bridge
  commutator, all conjoined in `standard_model_summary`.

- `UroboraeusNeutrino.lean`: neutrino oscillation over the PMNS
  matrix. Flavor-transition amplitude and probability with unit
  propagation phases; certain survival at trivial phases;
  Parseval total probability one for arbitrary unit phases with
  two-step closure; rephasing invariance of the mass columns
  (Majorana phases drop out); the nondegenerate reference mass
  point (Vandermonde 12, separated eigenvalues) with the
  Hermitian positive-semidefinite PMNS mass operator and the
  leptonic commutator-cube factorization; a positive seesaw
  scale reaching the reference light mass; and the moat-crossing
  and bridge-commutator witnesses, all conjoined in
  `neutrino_summary`.

- `UroboraeusPMNSMatrix.lean`: the horn torus PMNS point. The
  catalog mixing fractions sin squared theta12 = 4/13, sin
  squared theta23 = 128/221, sin squared theta13 = 1/48 are
  realized at an exact three-angle one-phase parameter point
  with quarter-turn Dirac phase; entry probabilities 141/208,
  47/156, 1/48, 376/663, 1457/3536 with first-row closure to
  one; nonzero Jarlskog invariant and commutator cube; Parseval
  total probability one for unit propagation phases with
  two-step closure; the moat-crossing and bridge-commutator
  witnesses, all conjoined in `pmns_matrix_summary`.

- `UroboraeusLepton.lean`: the lepton sector. The six-flavor
  census (three charged leptons, three neutrinos) as half of
  the twelve fermions; three generations stitched from two
  leptons each; the color-free character inside the
  16/48-component generation census; the one-generation
  hypercharge trace and cubic audits closing with the lepton
  entries; the nondegenerate reference mass point and the
  bridge commutator, all conjoined in `lepton_summary`.

- `UroboraeusSterileNeutrino.lean`: the sterile singlet extension.
  `ExtendedParticleKind` brings the particle census from 17 to 18
  while the gauge generator count stays at 12; the active leptons
  remain 6, the singlet sits outside the census, and the neutrino
  flavor count with the sterile is 7. The PRIME_POINT nondegeneracy,
  the seesaw bridge existence, the BRIDGE_COMM witness, and the
  three-generation stitch are all conjoined in
  `sterile_neutrino_summary`.

- `UroboraeusElectron.lean`: the electron. The charged-lepton
  census (three, one per generation) sits inside the six-lepton
  census; the electron mass is 511/1000 MeV and sits at the zero
  reference coordinate; the PRIME_POINT nondegeneracy, the seesaw
  bridge existence, the BRIDGE_COMM witness, the SEQAX two-step
  loop structure with its nonzero tempd2 factor, and the
  three-generation stitch are all conjoined in `electron_summary`.

- `UroboraeusMuon.lean`: the muon. Mass 5283/50 MeV, between 206
  and 208 electron masses, at reference coordinate one. The
  PRIME_POINT nondegeneracy, the seesaw bridge existence, the
  BRIDGE_COMM witness, the INFINITE_EXT unbounded loop tower
  (every cut continues with a nonzero term), the SEQAX two-step
  loop structure with its nonzero tempd2 factor, and the
  three-generation stitch are all conjoined in `muon_summary`.

- `UroboraeusTau.lean`: the tau lepton. Mass 1777 MeV, between
  16 and 17 muon masses, at reference coordinate two, its tuple
  the lepton tuple itself. The PRIME_POINT nondegeneracy, the
  BRIDGE_COMM witness, and the STITCH_3 three-generation census
  the tau closes are all conjoined in `tau_summary`.

- `UroboraeusElectronNeutrino.lean`: the electron neutrino. It
  sits at the zero reference coordinate it shares with the
  electron; the PRIME_POINT nondegeneracy, the BRIDGE_COMM
  witness, the STITCH_3 census, the Horn-point survival
  probability 141/208 with its full first row summing to one,
  and the nonzero Jarlskog invariant are all conjoined in
  `electron_neutrino_summary`.

- `UroboraeusMuonNeutrino.lean`: the muon neutrino. It sits
  at the unit reference coordinate it shares with the muon;
  the PRIME_POINT nondegeneracy, the BRIDGE_COMM witness, the
  STITCH_3 census, the Horn-point muon-to-tau appearance
  probability 376/663, the unit-phase survival probability
  one, the total column probability one, and the nonzero
  Jarlskog invariant are all conjoined in
  `muon_neutrino_summary`.

- `UroboraeusTauNeutrino.lean`: the tau neutrino. It sits at
  the heavy reference coordinate it shares with the tau; the
  PRIME_POINT nondegeneracy, the BRIDGE_COMM witness, the
  STITCH_3 census it closes, the Horn-point tau survival
  probability 1457/3536, the total column probability one,
  and the nonzero Jarlskog invariant are all conjoined in
  `tau_neutrino_summary`. The six leptons are now all
  decomposed: three charged, three neutral.

- `UroboraeusElectronHGen.lean`: the H-tagged electron. The
  H_closeomega gen-1 marker leaves the lepton tuple and every
  promoted atom unchanged, so generation is carried by the
  reference coordinate, not the marker: the tagged electron
  sits at coordinate zero with mass 511/1000 MeV and Horn-point
  survival probability 141/208. The PRIME_POINT
  nondegeneracy, the BRIDGE_COMM witness, and the STITCH_3
  census are all conjoined in `electron_h_gen_summary`.

- `UroboraeusMuonHGen.lean`: the H-tagged muon. Unlike the
  electron marker, the muon H marker moves the readout: the
  chirality axis steps from memoryless to one-step and both
  distances shorten. The marker registers the muons one-step
  decay character, not the generation number: the tagged muon
  sits at coordinate one, distinct from the electron point,
  mass 5283/50 MeV, Horn-point appearance probability 376/663.
  The PRIME_POINT nondegeneracy, the BRIDGE_COMM witness, the
  STITCH_3 census, and the nonzero Jarlskog invariant are all
  conjoined in `muon_h_gen_summary`.

- `UroboraeusTauHGen.lean`: the H-tagged tau. The marker steps
  the chirality axis to two-step and TEMPD2 promotes on both
  faces: memoryless, one step, two steps across electron,
  muon, tau, the marker ladder tracking the generation
  ladder. The tagged tau sits at coordinate two, distinct
  from both lower coordinates, mass 1777 MeV, Horn-point
  survival probability 1457/3536, two-step loop factor
  nonzero. The PRIME_POINT nondegeneracy, the BRIDGE_COMM
  witness, and the STITCH_3 census are all conjoined in
  `tau_h_gen_summary`.

- `UroboraeusElectronGGen.lean`: the G-tagged electron. The
  G_beta marker changes nothing in the measurement, mirroring
  the H test: the tuple is the canonical lepton tuple, the
  FP 1.9526 and EP 1.7 distances unchanged. The tagged
  electron sits at coordinate zero with mass 511/1000 MeV and
  Horn-point survival probability 141/208. The PRIME_POINT
  nondegeneracy, the BRIDGE_COMM witness, and the STITCH_3
  census are all conjoined in `electron_g_gen_summary`.

- `UroboraeusMuonGGen.lean`: the G-tagged muon. Unlike the
  electron G marker, the muon G marker moves the readout, but
  on the scope axis (local to mesoscale) where the H marker
  moved the chirality axis: the chirality axis stays
  memoryless and both distances shorten less than the H muon
  did (FP 1.91, EP 1.6509). The marker registers the muons
  mesoscale reach: a nonzero element at the intermediate
  reference scale. The tagged muon sits at coordinate one,
  strictly between the zero point and coordinate two, mass
  5283/50 MeV, Horn-point appearance probability 376/663.
  The PRIME_POINT nondegeneracy, the BRIDGE_EXIST witness,
  the BRIDGE_COMM witness, the STITCH_3 census, and the
  nonzero Jarlskog invariant are all conjoined in
  `muon_g_gen_summary`.

- `UroboraeusTauGGen.lean`: the G-tagged tau. The G ladder
  steps the scope axis where the H ladder stepped the
  chirality axis: local (electron, unchanged), mesoscale
  (muon), maximal (tau). The chirality axis stays memoryless
  throughout, and the distances come out at the lepton values
  (FP 1.9526, EP 1.7) even though the scope value tops its
  range. The tagged tau sits at coordinate two, strictly
  above both lower coordinates, mass 1777 MeV, Horn-point
  survival probability 1457/3536. The PRIME_POINT
  nondegeneracy, the BRIDGE_COMM witness, and the STITCH_3
  census are all conjoined in `tau_g_gen_summary`.

- `UroboraeusQuark.lean`: the generic quark. The tuple is
  the canonical lepton tuple and the readout agrees in every
  atom and distance (FP 1.9526, EP 1.7); what distinguishes
  the quark in the construction is the census and the audit:
  six kinds among twelve fermions, sixteen components per
  generation with color multiplicity six, and the
  one-generation anomaly cancellation across the audited
  hypercharge column. The PRIME_POINT nondegeneracy, the
  BRIDGE_COMM witness, and the STITCH_3 census are all
  conjoined in `quark_summary`.

- `UroboraeusUpQuark.lean`: the up quark, the lightest quark.
  The two-step chirality axis promotes TEMPD2 on both faces,
  and the exceptional face also promotes BRIDGE_COMP,
  BRIDGE_COMM, and STITCH_3: the two-step loop factor is
  nonzero, two loop steps compose through depth zero, and
  the probe commutator does not vanish. The up sits at the
  floor, reference coordinate zero, mass 216/100 MeV,
  positive and heavier than the electron floor. The floor
  content, the TEMPD2 factor, the composition, and the
  census are all conjoined in `up_quark_summary`.

- `UroboraeusDownQuark.lean`: the down quark, the heavier
  partner of the up. The two-step chirality axis promotes
  TEMPD2 on both faces; the exceptional face adds
  MOAT_CROSS and BRIDGE_COMP, and does not promote
  BRIDGE_COMM or STITCH_3. The two-step loop factor is
  nonzero, the dispersive and lattice intervals are
  separated by the witness, and two loop steps compose
  through depth zero. The down sits at reference coordinate
  one, mass 47/10 MeV, heavier than the up. The coordinate,
  the mass ordering, the TEMPD2 factor, the MOAT_CROSS
  separation, and the composition are all conjoined in
  `down_quark_summary`.

- `UroboraeusStrangeQuark.lean`: the strange quark, the
  second-generation down-type quark. The sealed criticality
  axis promotes PHI_C on both faces, realized by the mass
  round trip sqrt(m^2) = m; the two-step chirality axis
  promotes TEMPD2 on both faces; the exceptional face adds
  MOAT_CROSS and MOAT_PARITY, the interval separation and
  opposite-parity gap with the tagged point not its own
  negation. The strange sits at reference coordinate one,
  mass 95 MeV, heavier than the down. The round trip, the
  TEMPD2 factor, the separation, the parity, and the census
  are all conjoined in `strange_quark_summary`.
- `UroboraeusCharmQuark.lean` — the charm quark: mass
  1270 MeV heavier than up, reference coordinate one,
  PHI_C mass round trip, TEMPD2 two-step loop factor,
  BRIDGE_COMP two-step composition, MOAT_PARITY,
  BRIDGE_COMM probe commutator; `charm_quark_summary`.
- `UroboraeusBottomQuark.lean` — the bottom quark: mass
  4180 MeV heavier than charm, reference coordinate two,
  TEMPD2 two-step distinctness, BRIDGE_COMP composition,
  BRIDGE_COMM commutator, STITCH_3 census, MOAT_BRIDGE_TYPE
  interval split; `bottom_quark_summary`.
- `UroboraeusTopQuark.lean` — the top quark: mass
  173000 MeV heavier than bottom, reference coordinate
  two, PHI_C mass round trip, TEMPD2 two-step
  distinctness, BRIDGE_COMP, BRIDGE_COMM, STITCH_3,
  MOAT_BRIDGE_TYPE; `top_quark_summary`.
- `UroboraeusMassGeneration.lean` — the mass generation
  formula: electron floor zero attained, floor broadcast
  over generations, PHI_C floor round trip, one-step
  distinctness, BRIDGE_COMM, MOAT_BRIDGE_TYPE;
  `mass_generation_formula_summary`.
- `UroboraeusHiggs.lean` — the Higgs boson: mass
  12509/100 GeV, SEQAX two-step composition, PHI_C mass
  round trip, TEMPD2, PRIME_POINT, MOAT_CROSS,
  BRIDGE_COMM, BRIDGE_EXIST; `higgs_boson_summary`.
- `UroboraeusPhoton.lean` — the photon: massless gauge
  quantum, PM_Z2 even floor with negation invariance,
  MOAT_CROSS, BRIDGE_COMM, BRIDGE_EXIST, STITCH_3,
  MOAT_BRIDGE_TYPE; `photon_summary`.
- `UroboraeusWBoson.lean` — the W boson: mass 8038/100
  GeV below the Higgs mass, SEQAX two-step composition,
  TEMPD2, PRIME_POINT, MOAT_CROSS, BRIDGE_COMM,
  BRIDGE_EXIST; `w_boson_summary`.
- `UroboraeusZBoson.lean` — the Z boson: mass 9119/100
  GeV between the W and the Higgs, SEQAX two-step
  composition, TEMPD2, PRIME_POINT, BRIDGE_COMM,
  BRIDGE_EXIST; `z_boson_summary`.

- `UroboraeusGluon.lean` — the gluon: massless strong-force quantum, PHI_C round trip on zero, SEQAX two-step composition, BRIDGE_COMM; `gluon_summary`.

- `UroboraeusGraviton.lean` — the graviton: hypothetical gravity quantum at the reference floor, HOLOGRAPHIC_STATE and HOLOBOUND embodiment, BROADCAST_TRANSCENDENCE, PHI_C; `graviton_summary`.

- `UroboraeusProton.lean` — the proton: stable hadron at 938.272 MeV, no FP promotions, BRIDGE_COMM and STITCH_3 on the exceptional face; `proton_summary`.

- `UroboraeusNeutronBaryon.lean` — the neutron baryon: unstable hadron at 939.565 MeV, HOLOBOUND and ETERNAL_FIXEDPOINT on FP, INFINITE_EXT and INFINITE_STITCH on EP; `neutron_baryon_summary`.

- `UroboraeusDarkMatter.lean` — dark matter: gravitationally present with no FP promotions, BRIDGE_COMM, BRIDGE_EXIST, and STITCH_3 on the exceptional face; `dark_matter_summary`.

- `UroboraeusDarkEnergy.lean` — dark energy: uniform vacuum density at the middle reference eigenvalue, PHI_C on both faces, STITCH_3 on the exceptional face; `dark_energy_summary`.

- `UroboraeusAxion.lean` — the axion: pseudoscalar dark matter candidate, no FP promotions, PRIME_POINT, BRIDGE_COMM, BRIDGE_EXIST, and STITCH_3 on the exceptional face; `axion_summary`.

- `UroboraeusInflaton.lean` — the inflaton: zero scale on the reference spectrum, the
  holographic state and holobound on both faces (the scale as a broadcast floor), the
  sealed-axis PHI_C square root, the eternal fixed-point tower on the fixed-point face
  becoming the infinite stitch on the exceptional face, BRIDGE_COMM, and the capstone
  `inflaton_summary`.

- `UroboraeusHiggsPotential.lean` — the Higgs potential: unit depth, the sealed-axis
  PHI_C square root on both faces, MOAT_CROSS and BRIDGE_EXIST on the exceptional face,
  BRIDGE_COMM and STITCH_3 there, and the capstone `higgs_potential_summary`.

- `UroboraeusCosmologicalConstant.lean` — the cosmological constant: zero in normalized
  units at the floor of the reference spectrum, the holographic state and holobound on
  both faces (the inflaton tuple, so the same readout), the eternal fixed point tower on
  the fixed point face becoming the infinite stitch on the exceptional face, and the
  capstone `cosmological_constant_summary`.

- `UroboraeusVacuumEnergy.lean` — the vacuum energy density: zero in normalized units
  at the floor of the reference spectrum, the holographic state and holobound on both
  faces, no PHI_C (supercritical criticality), the eternal fixed point tower on the
  fixed point face becoming the infinite stitch on the exceptional face, with
  BRIDGE_COMM, BRIDGE_EXIST, and MOAT_BRIDGE_TYPE there, and the capstone
  `vacuum_energy_summary`.

- `UroboraeusStrongCoupling.lean` — the strong coupling at the Z scale (118/1000):
  the sealed-axis PHI_C square root on both faces, the eternal fixed point tower on
  the fixed point face becoming the infinite stitch on the exceptional face, with
  MOAT_CROSS, BRIDGE_COMM, INFINITE_EXT, and STITCH_3 there, and the capstone
  `strong_coupling_summary`.

- `UroboraeusWowSignal.lean` — the WOW signal: unit strength, the sealed-axis PHI_C
  square root and BROADCAST_TRANSCENDENCE on both faces (the narrowest readout in the
  cosmology series), and the capstone `wow_signal_summary`.

- `UroboraeusHubble.lean` — the Hubble constant: unit rate at reference coordinate one,
  the holographic state and holobound on both faces, SEQAX and TEMPD2 (the two-step loop
  factor and generation-three distinctness), the sealed-axis PHI_C square root, BRIDGE_COMM
  on the exceptional face, and the capstone `hubble_summary`.

- `UroboraeusFineStructure.lean` — the fine-structure constant (1/137): the vacuum
  energy tuple, so the same readout: holographic state and holobound on both faces, no
  PHI_C (supercritical criticality), the eternal fixed point tower becoming the infinite
  stitch on the exceptional face, with BRIDGE_COMM, BRIDGE_EXIST, and MOAT_BRIDGE_TYPE
  there, and the capstone `fine_structure_summary`.
- `UroboraeusPlanck.lean` — decomposition of `planck_constant` (quantum of action), holographic/holobound/broadcast/eternal fixed point on the fixed-point face, bridge commutator/existence and infinite stitch on the exceptional face. Capstone `planck_summary`.
- `UroboraeusSpeedOfLight.lean` — decomposition of `speed_of_light_constant` (vacuum causal boundary), holographic/holobound/broadcast/eternal fixed point on the fixed-point face, bridge commutator/existence, infinite stitch, and moat-bridge type on the exceptional face. Capstone `speed_of_light_summary`.
- `UroboraeusReducedPlanck.lean` — decomposition of `reduced_planck_constant` (angular quantum of action), holographic/holobound/broadcast/eternal fixed point on the fixed-point face, infinite stitch and moat-bridge type on the exceptional face. Capstone `reduced_planck_summary`.
- `UroboraeusGravitationalConstant.lean` — decomposition of `gravitational_constant` (Newtonian coupling), holographic/holobound/eternal fixed point on the fixed-point face, bridge commutator/existence, three-generation stitch, infinite stitch, and moat-bridge type on the exceptional face. Capstone `gravitational_constant_summary`.
- `UroboraeusElementaryCharge.lean` — decomposition of `elementary_charge` (unit charge), bridge commutator and bridge existence on the exceptional face, fixed-point face promoting nothing. Capstone `elementary_charge_summary`.
- `UroboraeusWickRotation.lean` — decomposition of `wick_rotation` (t to -i tau substitution), sequential axis and critical gate on the fixed-point face, moat cross on the exceptional face. Capstone `wick_rotation_summary`.
- `UroboraeusPlanckScale.lean` — decomposition of `planck_scale_regime` (quantum-gravitational threshold), sequential axis/critical gate/eternal fixed point on the fixed-point face, bridge commutator, infinite stitch, and moat-bridge type on the exceptional face. Capstone `planck_scale_summary`.
- `UroboraeusWickRotationEP.lean` — decomposition of `wick_rotation_EP` (non-Hermitian exceptional point), eternal fixed point on the fixed-point face, bridge commutator, three-generation stitch, and infinite stitch on the exceptional face. Capstone `wick_rotation_ep_summary`.
- `UroboraeusTwoBody.lean` — decomposition of `two_body_problem` (integrable Kepler problem), fixed-point face promoting nothing, bridge existence and three-generation stitch on the exceptional face. Capstone `two_body_summary`.
- `UroboraeusThreeBody.lean` — decomposition of `three_body_problem` (chaotic non-integrable problem), critical gate on the fixed-point face, bridge existence and three-generation stitch on the exceptional face. Capstone `three_body_summary`.
- `UroboraeusHornTorus.lean` — decomposition of `three_body_horn_torus` (horn threshold), sequential axis/critical gate/two-step factor on the fixed-point face, moat cross and bridge existence on the exceptional face. Capstone `horn_torus_summary`.
- `UroboraeusBlackHole.lean` — decomposition of `black_hole_generic` (singularity and event horizon), holographic/holobound/sequential/critical gate/eternal fixed point on the fixed-point face, bridge commutator and infinite stitch on the exceptional face. Capstone `black_hole_summary`.
- Module 84 `UroboraeusBlackHoleAstrophys` (`black_hole_astrophysical`): holographic state, sequential axis, critical gate and eternal fixed point on the fixed-point face; moat cross, bridge commutator and infinite stitch on the exceptional face. Umbrella at 8114 jobs.
- Module 85 `UroboraeusGravitationalCouplingGate` (`gravitational_coupling_gate`): holographic state, broadcast transcendence and eternal fixed point on the fixed-point face; moat cross, bridge commutator, bridge existence, infinite stitch and moat-bridge type on the exceptional face. Umbrella at 8115 jobs.
- Module 86 `UroboraeusBridgeGateV3` (`bridge_gate_v3`): holographic state, broadcast transcendence, critical gate and eternal fixed point on the fixed-point face; moat cross, bridge commutator, bridge existence and infinite stitch on the exceptional face. Umbrella at 8116 jobs.
- Module 87 `UroboraeusModBridgeGraviton` (`mod_bridge_construct_graviton`): holographic state, critical gate and eternal fixed point on the fixed-point face; moat cross, bridge commutator, bridge existence, three-generation stitch and infinite stitch on the exceptional face. Umbrella at 8117 jobs.
- Module 88 `UroboraeusFiveConstantRing` (`five_constant_ring`): sequential axis, critical gate and two-step factor on the fixed-point face; prime point, moat cross, bridge commutator and bridge existence on the exceptional face. Umbrella at 8118 jobs.
- Module 89 `UroboraeusPenroseInequality` (`penrose_inequality`): holographic state and two-step factor on the fixed-point face; three-generation stitch on the exceptional face. Umbrella at 8119 jobs.
- Module 90 `UroboraeusYangMillsMassGap` (`yang_mills_mass_gap`): fixed-point face promotes nothing; prime point, moat cross, bridge commutator, infinite extension, three-generation stitch and moat-bridge type on the exceptional face. Umbrella at 8120 jobs.
- Module 91 `UroboraeusSolarSystem` (`solar_system`): eternal fixed point alone on the fixed-point face; bridge existence, three-generation stitch, infinite stitch and moat-bridge type on the exceptional face. Umbrella at 8121 jobs.
- Module 92 `UroboraeusJupiter` (`jupiter`): eternal fixed point alone on the fixed-point face; infinite extension, bridge existence, three-generation stitch, infinite stitch and moat-bridge type on the exceptional face. Umbrella at 8122 jobs.
- Module 93 `UroboraeusGreatAttractor` (`great_attractor`): sequential axis alone on the fixed-point face; prime point, moat cross, bridge existence and moat-bridge type on the exceptional face. Umbrella at 8123 jobs.
- Module 94 `UroboraeusStellarFeedback` (`stellar_feedback_core`): broadcast transcendence and critical gate on the fixed-point face; bridge existence and moat-bridge type on the exceptional face. Umbrella at 8124 jobs.
- Module 95 `UroboraeusLigoVirgoKagraGw` (`ligo_virgo_kagra_gw`): holographic state and critical gate on the fixed-point face; bridge commutator, three-generation stitch and moat-bridge type on the exceptional face. Umbrella at 8125 jobs.
- Module 96 `UroboraeusS241125n` (`S241125n_triple_coincidence`): holographic state and critical gate on the fixed-point face; bridge commutator, three-generation stitch and moat-bridge type on the exceptional face, at the same type as module 95. Umbrella at 8126 jobs.
- Module 97 `UroboraeusSiliconIonBeam` (`silicon_ion_beam`): sequential axis alone on the fixed-point face; bridge existence on the exceptional face. Umbrella at 8127 jobs.
- Module 98 `UroboraeusLatticeQcd` (`lattice_qcd_approach`): critical gate alone on the fixed-point face; prime point, infinite extension and three-generation stitch on the exceptional face. Umbrella at 8128 jobs.
- Module 99 `UroboraeusSu2YangMills` (`su2_yang_mills`): broadcast transcendence, critical gate and two-step factor on the fixed-point face; bridge commutator, infinite extension and bridge existence on the exceptional face. Umbrella at 8129 jobs.
- Module 100 `UroboraeusSu3YangMills` (`su3_yang_mills`): holographic state, holobound, broadcast transcendence, critical gate and eternal fixed point on the fixed-point face; bridge commutator, infinite extension, infinite stitch and moat-bridge type on the exceptional face. Umbrella at 8130 jobs.
- Module 101 `UroboraeusWimp` (`wimp`): fixed-point face promoting nothing; prime point, bridge commutator, bridge existence and three-generation stitch on the exceptional face. Umbrella at 8131 jobs.
- Module 102 `UroboraeusStructureFormation` (`structure_formation_era`): fixed-point face promoting nothing; bridge existence and moat-bridge type on the exceptional face. Umbrella at 8132 jobs.
- Module 103 `UroboraeusSuperheavyDm`: `topdown_superheavy_dm_decay`; FP promotes TEMPD2, EP promotes BRIDGE_COMM BRIDGE_EXIST TEMPD2 MOAT_BRIDGE_TYPE; umbrella 8133 jobs.
- Module 104 `UroboraeusAxionQcdCoupled`: `axion_qcd_coupled`; FP promotes SEQAX PHI_C, EP promotes BRIDGE_COMM SEQAX PHI_C; umbrella 8134 jobs.
- Module 105 `UroboraeusPhotonAxion`: `photon_axion_mixing_uhecr`; FP promotes SEQAX TEMPD2, EP promotes MOAT_CROSS BRIDGE_COMM BRIDGE_EXIST SEQAX TEMPD2; umbrella 8135 jobs.
- Module 106 `UroboraeusLiquidAxionic`: `liquid_crystalline_axionic_algebra`; FP promotes HOLOGRAPHIC_STATE HOLOBOUND PHI_C TEMPD2, EP promotes HOLOGRAPHIC_STATE HOLOBOUND BRIDGE_COMM BRIDGE_EXIST STITCH_3 PHI_C TEMPD2; umbrella 8136 jobs.
- Module 107 `UroboraeusAxionicAnyonic`: `axionic_anyonic_frobenioid_algebra`; FP promotes HOLOGRAPHIC_STATE HOLOBOUND PHI_C ETERNAL_FIXEDPOINT, EP promotes HOLOGRAPHIC_STATE HOLOBOUND BRIDGE_COMM BRIDGE_EXIST STITCH_3 PHI_C INFINITE_STITCH; umbrella 8137 jobs.
- Module 108 `UroboraeusTripleJoin`: `triple_join_de_inf_ax`; FP promotes HOLOGRAPHIC_STATE HOLOBOUND BROADCAST_TRANSCENDENCE PHI_C ETERNAL_FIXEDPOINT, EP promotes HOLOGRAPHIC_STATE HOLOBOUND BRIDGE_COMM BROADCAST_TRANSCENDENCE PHI_C INFINITE_STITCH MOAT_BRIDGE_TYPE; umbrella 8138 jobs.
- Module 109 `UroboraeusQuadJoin`: `quad_join_de_inf_ax_higgs`; FP promotes HOLOGRAPHIC_STATE HOLOBOUND BROADCAST_TRANSCENDENCE PHI_C ETERNAL_FIXEDPOINT, EP promotes HOLOGRAPHIC_STATE HOLOBOUND BRIDGE_COMM BROADCAST_TRANSCENDENCE PHI_C INFINITE_STITCH MOAT_BRIDGE_TYPE; same type as module 108; umbrella 8139 jobs.
- Module 110 `UroboraeusAllFiveJoin`: `all_five_join`; FP promotes HOLOGRAPHIC_STATE HOLOBOUND BROADCAST_TRANSCENDENCE PHI_C ETERNAL_FIXEDPOINT, EP promotes HOLOGRAPHIC_STATE HOLOBOUND BRIDGE_COMM BROADCAST_TRANSCENDENCE PHI_C INFINITE_STITCH MOAT_BRIDGE_TYPE; same type as module 109; umbrella 8140 jobs.
- Module 111 `UroboraeusSixMeet`: `six_meet_de_inf_ax_higgs_grav_dm`; FP promotes nothing, EP promotes PRIME_POINT MOAT_CROSS BRIDGE_COMM BRIDGE_EXIST STITCH_3; tier O0 on both faces; umbrella 8141 jobs.
- Module 112 `UroboraeusSevenMeet`: `seven_meet_de_inf_ax_higgs_grav_dm_omg`; FP promotes nothing, EP promotes PRIME_POINT BRIDGE_COMM BRIDGE_EXIST STITCH_3; tier O0 on both faces; umbrella 8142 jobs.
- Module 113 `UroboraeusEightMeet`: `eight_meet_de_inf_ax_higgs_grav_dm_omg_wow`; FP promotes nothing, EP promotes PRIME_POINT BRIDGE_EXIST STITCH_3; tier O0 on both faces; umbrella 8143 jobs.
- Module 114 `UroboraeusNineMeet`: `nine_system_meet`; FP promotes nothing, EP promotes PRIME_POINT BRIDGE_EXIST STITCH_3; tier O0 on both faces; same type as module 113; umbrella 8144 jobs.
- Module 115 `UroboraeusSixJoin`: `six_join_de_inf_ax_higgs_grav_dm`; FP promotes HOLOGRAPHIC_STATE HOLOBOUND BROADCAST_TRANSCENDENCE PHI_C ETERNAL_FIXEDPOINT, EP promotes HOLOGRAPHIC_STATE HOLOBOUND BRIDGE_COMM BROADCAST_TRANSCENDENCE PHI_C INFINITE_STITCH MOAT_BRIDGE_TYPE; same type as module 110; umbrella 8145 jobs.
- Module 116 `UroboraeusSevenJoin`: `seven_join_de_inf_ax_higgs_grav_dm_omg`; FP promotes HOLOGRAPHIC_STATE HOLOBOUND BROADCAST_TRANSCENDENCE ETERNAL_FIXEDPOINT, EP promotes HOLOGRAPHIC_STATE HOLOBOUND BRIDGE_COMM BROADCAST_TRANSCENDENCE INFINITE_STITCH MOAT_BRIDGE_TYPE; tier O0 on both faces; umbrella 8146 jobs.
- Module 117 `UroboraeusEightJoin`: `eight_join_de_inf_ax_higgs_grav_dm_omg_wow`; FP promotes HOLOGRAPHIC_STATE HOLOBOUND BROADCAST_TRANSCENDENCE ETERNAL_FIXEDPOINT, EP promotes HOLOGRAPHIC_STATE HOLOBOUND BRIDGE_COMM BROADCAST_TRANSCENDENCE INFINITE_STITCH MOAT_BRIDGE_TYPE; tier O0 on both faces; same type as module 116; umbrella 8147 jobs.
- Module 118 `UroboraeusNineJoin`: `nine_system_join`; FP promotes HOLOGRAPHIC_STATE HOLOBOUND BROADCAST_TRANSCENDENCE ETERNAL_FIXEDPOINT, EP promotes HOLOGRAPHIC_STATE HOLOBOUND BRIDGE_COMM BROADCAST_TRANSCENDENCE INFINITE_STITCH MOAT_BRIDGE_TYPE; tier O0 on both faces; same type as module 117; umbrella 8148 jobs.
- Module 119 `UroboraeusDarkSectorMeet`: `dark_sector_meet`; FP promotes nothing, EP promotes BRIDGE_COMM BRIDGE_EXIST STITCH_3; tier O0 on both faces; umbrella 8149 jobs.
- Module 120 `UroboraeusHadronGaugeMeet`: `hadron_gauge_meet`; FP promotes nothing, EP promotes PRIME_POINT BRIDGE_COMM STITCH_3; tier O0 on both faces; umbrella 8150 jobs.
- Module 121 `UroboraeusUniversalParticleMeet`: `universal_particle_meet`; FP promotes nothing, EP promotes PRIME_POINT BRIDGE_COMM STITCH_3; tier O0 on both faces; same type as module 120; umbrella 8151 jobs.
- Module 122 `UroboraeusDarkEnergyInflatonMeet`: `dark_energy_inflaton_meet`; FP promotes HOLOGRAPHIC_STATE HOLOBOUND BROADCAST_TRANSCENDENCE PHI_C ETERNAL_FIXEDPOINT, EP promotes HOLOGRAPHIC_STATE HOLOBOUND BRIDGE_COMM BROADCAST_TRANSCENDENCE PHI_C INFINITE_STITCH; tier O1 on both faces; umbrella 8152 jobs.
- Module 123 `UroboraeusMeetHeBi`: `meet_he_bi`; FP promotes PHI_C, EP promotes MOAT_CROSS BRIDGE_EXIST STITCH_3 PHI_C; tier O1 on both faces; umbrella 8153 jobs.
- Module 124 `UroboraeusMeetHeBiGa`: `meet_he_bi_ga`; FP promotes nothing, EP promotes PRIME_POINT MOAT_CROSS STITCH_3; tier O0 on both faces; umbrella 8154 jobs.
- Module 125 `UroboraeusMeetHeBiGaDi`: `meet_he_bi_ga_di`; FP promotes nothing, EP promotes PRIME_POINT STITCH_3; tier O0 on both faces; umbrella 8155 jobs.
- Module 126 `UroboraeusGaugeBosonFloor`: `gauge_boson_floor`; FP promotes SEQAX PHI_C, EP promotes BRIDGE_COMM BRIDGE_EXIST SEQAX PHI_C; tier O1 on both faces; umbrella 8156 jobs.
- Module 127 `UroboraeusKitaevChainMajorana`: `kitaev_chain_majorana`; FP promotes nothing, EP promotes PRIME_POINT BRIDGE_COMM INFINITE_EXT BRIDGE_EXIST STITCH_3; tier O0 on both faces; umbrella 8157 jobs.
- Module 128 `UroboraeusFqhMooreRead`: `fqh_moore_read`; FP promotes nothing, EP promotes MOAT_CROSS BRIDGE_COMM INFINITE_EXT BRIDGE_EXIST STITCH_3 MOAT_BRIDGE_TYPE; tier O0 on both faces; umbrella 8158 jobs.
- Module 129 `UroboraeusTopologicalInsulatorBi2Se3`: `topological_insulator_bi2se3`; FP promotes nothing, EP promotes BRIDGE_COMM BRIDGE_EXIST STITCH_3 MOAT_BRIDGE_TYPE; tier O0 on both faces; umbrella 8159 jobs.
- Module 130 `Heliopause`: `heliopause`; FP (none) EP MOAT_CROSS, BRIDGE_EXIST, STITCH_3, MOAT_BRIDGE_TYPE; tier O0/O0; umbrella 8160 jobs.
- Module 131 `Skyrmion`: `skyrmion`; FP PHI_C EP BRIDGE_EXIST, STITCH_3, PHI_C, MOAT_BRIDGE_TYPE; tier O1/O1; umbrella 8161 jobs.
- Module 132 `OmgParticle`: `omg_particle`; FP SEQAX, PHI_C, ZWIND EP PRIME_POINT, BRIDGE_COMP, BRIDGE_EXIST, SEQAX, PHI_C, WIND_BRIDGE; tier O2/O2; umbrella 8162 jobs.
- Module 133 `GenericAstrophysicalSource`: `generic_astrophysical_source`; FP SEQAX, PHI_C EP PRIME_POINT, BRIDGE_EXIST, SEQAX, PHI_C, MOAT_BRIDGE_TYPE; tier O1/O1; umbrella 8163 jobs.
- Module 134 `AmaterasuParticle`: `amaterasu_particle`; FP SEQAX EP BRIDGE_COMM, SEQAX; tier O0/O0; umbrella 8164 jobs.
- Module 135 `GzkResolutionNewPhysics`: `gzk_resolution_new_physics`; FP HOLOBOUND, BROADCAST_TRANSCENDENCE, PHI_C, ETERNAL_FIXEDPOINT EP HOLOBOUND, BRIDGE_COMM, BROADCAST_TRANSCENDENCE, PHI_C, INFINITE_STITCH; tier O1/O1; umbrella 8165 jobs.
- Module 136 `OhMyGodParticle`: `oh_my_god_particle`; FP (none) EP MOAT_CROSS, BRIDGE_COMM, STITCH_3; tier O0/O0; umbrella 8166 jobs.
- Module 137 `FtlQuantumTunnel`: `FTL_quantum_tunnel`; FP BROADCAST_TRANSCENDENCE, PHI_C EP BRIDGE_COMM, BRIDGE_EXIST, BROADCAST_TRANSCENDENCE, PHI_C; tier O1/O1; umbrella 8167 jobs.
- Module 138 `FtlTachyonComm`: `FTL_tachyon_comm`; FP SEQAX, TEMPD2 EP SEQAX, TEMPD2; tier O0/O0; umbrella 8168 jobs.
- Module 139 `EarthUnifiedFramework`: `earth_unified_framework`; FP SEQAX, PHI_C, ETERNAL_FIXEDPOINT EP SEQAX, PHI_C, INFINITE_STITCH, MOAT_BRIDGE_TYPE; tier O1/O1; umbrella 8169 jobs.
- Module 140 `EprParadox`: `EPR_paradox`; FP HOLOBOUND, SEQAX, TEMPD2 EP HOLOBOUND, BRIDGE_COMM, SEQAX, TEMPD2, MOAT_BRIDGE_TYPE; tier O1/O1; umbrella 8170 jobs.
- Module 141 `QuantumEraser`: `quantum_eraser`; FP SEQAX, TEMPD2 EP MOAT_CROSS, BRIDGE_COMM, SEQAX, TEMPD2, MOAT_BRIDGE_TYPE; tier O1/O1; umbrella 8171 jobs.
- Module 142 `StringTheory`: `string_theory`; FP HOLOBOUND, SEQAX, ETERNAL_FIXEDPOINT EP HOLOBOUND, BRIDGE_COMM, SEQAX, INFINITE_STITCH, MOAT_BRIDGE_TYPE; tier O1/O1; umbrella 8172 jobs.
- Module 143 `ReevesMassFromFrequency`: `reeves_mass_from_frequency`; FP (none) EP STITCH_3, MOAT_BRIDGE_TYPE; tier O0/O0; umbrella 8174 jobs.
- Module 144 `PlasmaPhysics`: `plasma_physics`; FP SEQAX, TEMPD2 EP PRIME_POINT, MOAT_CROSS, BRIDGE_EXIST, SEQAX, TEMPD2, MOAT_BRIDGE_TYPE; tier O1/O1; umbrella 8175 jobs.
- Module 145 `ComptonWavelength`: `compton_wavelength`; FP HOLOBOUND, BROADCAST_TRANSCENDENCE, PHI_C, TEMPD2 EP HOLOBOUND, BRIDGE_COMM, BROADCAST_TRANSCENDENCE, PHI_C, TEMPD2, MOAT_BRIDGE_TYPE; tier O1/O1; umbrella 8176 jobs.
- Module 146 `IsmDarkMatterInteraction`: `ism_dark_matter_interaction`; FP (none) EP INFINITE_EXT, BRIDGE_EXIST, STITCH_3, MOAT_BRIDGE_TYPE; tier O0/O0; umbrella 8177 jobs.
- Module 147 `QuantumVacuumFluctuation`: `quantum_vacuum_fluctuation`; FP HOLOBOUND, PHI_C EP HOLOBOUND, BRIDGE_COMM, BRIDGE_EXIST, STITCH_3, PHI_C; tier O1/O1; umbrella 8178 jobs.
- Module 148 `PulsarWindNebula`: `pulsar_wind_nebula`; FP (none) EP MOAT_CROSS, MOAT_PARITY, BRIDGE_COMM, BRIDGE_EXIST, STITCH_3; tier O0/O0; umbrella 8179 jobs.
- Module 149 `EarthTheoryFramework`: `earth_theory_framework`; FP SEQAX, PHI_C, TEMPD2 EP MOAT_CROSS, BRIDGE_COMM, SEQAX, PHI_C, TEMPD2, MOAT_BRIDGE_TYPE; tier O1/O1; umbrella 8180 jobs.
- Module 150 `PulsarRadio`: `pulsar_radio`; FP BROADCAST_TRANSCENDENCE EP MOAT_CROSS, BROADCAST_TRANSCENDENCE; tier O0/O0; umbrella 8181 jobs.
- Module 151 `MagneticMonopole`: `magnetic_monopole`; FP PHI_C EP STITCH_3, PHI_C; tier O1/O1; umbrella 8182 jobs.
- Module 152 `OneWaySpeedMeasurement`: `one_way_speed_measurement`; FP SEQAX, EP MOAT_CROSS and SEQAX; tier O0/O0; umbrella 8183 jobs.
- Module 153 `PreTransitionState`: `pre_transition_state`; FP PHI_C, EP PRIME_POINT and STITCH_3 and PHI_C; tier O1/O1; umbrella 8184 jobs.
- Module 154 `PostTransitionState`: `post_transition_state`; FP HOLOGRAPHIC_STATE, HOLOBOUND, BROADCAST_TRANSCENDENCE, PHI_C, TEMPD2, EP adds BRIDGE_COMM and MOAT_BRIDGE_TYPE; tier O1/O1; umbrella 8185 jobs.
- Module 155 `ExtraDimensionalEntity`: `extradimensional_entity`; FP HOLOGRAPHIC_STATE, HOLOBOUND, ETERNAL_FIXEDPOINT, EP adds BRIDGE_COMM, STITCH_3, INFINITE_STITCH, MOAT_BRIDGE_TYPE; tier O0/O0; umbrella 8186 jobs.
- Module 156 `ExtraUniversalEntity`: `extrauniversal_entity`; FP SEQAX, EP INFINITE_EXT and SEQAX; tier O0/O0; umbrella 8187 jobs.
- Module 157 `RelationalExistence`: `relational_existence`; FP BROADCAST_TRANSCENDENCE, PHI_C, EP BROADCAST_TRANSCENDENCE, PHI_C; tier O1/O1; umbrella 8188 jobs.
- Module 158 `PenroseBlackHole`: `penrose_black_hole`; FP HOLOGRAPHIC_STATE, HOLOBOUND, BROADCAST_TRANSCENDENCE, PHI_C, ETERNAL_FIXEDPOINT, EP adds BRIDGE_COMM, INFINITE_STITCH, MOAT_BRIDGE_TYPE; tier O1/O1; umbrella 8189 jobs.
- Module 159 `TopologicalCriticalMaterial`: `topological_critical_material`; FP HOLOGRAPHIC_STATE, HOLOBOUND, BROADCAST_TRANSCENDENCE, PHI_C, ETERNAL_FIXEDPOINT, EP adds BRIDGE_COMM, INFINITE_STITCH, MOAT_BRIDGE_TYPE; tier O1/O1; umbrella 8190 jobs.
- Module 160 `QuantumHallCritical`: `quantum_hall_critical`; FP HOLOGRAPHIC_STATE, HOLOBOUND, BROADCAST_TRANSCENDENCE, PHI_C, ETERNAL_FIXEDPOINT, EP adds BRIDGE_COMM, INFINITE_STITCH, MOAT_BRIDGE_TYPE; tier O1/O1; umbrella 8191 jobs.
- Module 161 `Ferromagnetism`: `ferromagnetism`; FP PHI_C, EP PRIME_POINT, BRIDGE_EXIST, STITCH_3, PHI_C; tier O1/O1; umbrella 8192 jobs.
- Module 162 `Antiferromagnetism`: `antiferromagnetism`; FP PHI_C, EP PRIME_POINT, STITCH_3, PHI_C; tier O1/O1; umbrella 8193 jobs.
- Module 163 `Ferrimagnetism`: `ferrimagnetism`; FP PHI_C, EP PRIME_POINT, BRIDGE_EXIST, STITCH_3, PHI_C, MOAT_BRIDGE_TYPE; tier O1/O1; umbrella 8194 jobs.
- Module 164 `Paramagnetism`: `paramagnetism`; FP none, EP PRIME_POINT, STITCH_3; tier O0/O0; umbrella 8195 jobs.
- Module 165 `Diamagnetism`: `diamagnetism`; FP none, EP PRIME_POINT, STITCH_3; tier O0/O0; umbrella 8196 jobs.
- Module 166 `SpinGlass`: `spin_glass`; FP TEMPD2, EP PRIME_POINT, STITCH_3, TEMPD2; tier O0/O0; umbrella 8197 jobs.
- Module 167 `QuantumSpinLiquid`: `quantum_spin_liquid`; FP PHI_C, TEMPD2, EP BRIDGE_COMM, STITCH_3, PHI_C, TEMPD2; tier O1/O1; umbrella 8198 jobs.
- Module 168 `BcsSuperconductivity`: `bcs_superconductivity`; FP promotes no atom; EP promotes PRIME_POINT, STITCH_3; tier O0; umbrella 8199 jobs.
- Module 169 `HeliumSuperfluid`: `helium_superfluid`; FP promotes SEQAX, PHI_C, ETERNAL_FIXEDPOINT; EP promotes BRIDGE_COMM, SEQAX, PHI_C, INFINITE_STITCH; tier O1; umbrella 8200 jobs.
- Module 170 `TopologicalCarbonAllotrope`: `topological_carbon_allotrope`; FP promotes no atom; EP promotes INFINITE_EXT, STITCH_3; tier O0; umbrella 8201 jobs.
- Module 171 `TokamakFusion`: `tokamak_fusion`; FP promotes PHI_C; EP promotes PRIME_POINT, BRIDGE_COMM, STITCH_3, PHI_C; tier O1; umbrella 8202 jobs.
- Module 172 `StellaratorFusion`: `stellarator_fusion`; FP promotes HOLOBOUND, PHI_C, TEMPD2; EP promotes HOLOBOUND, BRIDGE_COMM, STITCH_3, PHI_C, TEMPD2; tier O1; umbrella 8203 jobs.
- Module 173 `SuperconductingQubits`: `superconducting_qubits`; FP promotes no atom; EP promotes PRIME_POINT, BRIDGE_COMM, STITCH_3; tier O0; umbrella 8204 jobs.
- Module 174 `TopologicalQubits`: `topological_qubits`; FP promotes HOLOBOUND, BROADCAST_TRANSCENDENCE, PHI_C, TEMPD2; EP promotes HOLOBOUND, BRIDGE_COMM, BROADCAST_TRANSCENDENCE, PHI_C, TEMPD2, MOAT_BRIDGE_TYPE; tier O1; umbrella 8205 jobs.
- Module 175 `QuantumAnnealing`: `quantum_annealing`; FP promotes PHI_C; EP promotes PRIME_POINT, STITCH_3, PHI_C; tier O1; umbrella 8206 jobs.
- Module 176 `NeutralAtomQubits`: `neutral_atom_qubits`; FP promotes no atom; EP promotes PRIME_POINT, BRIDGE_COMM, STITCH_3; tier O0; umbrella 8207 jobs.
- Module 177 `CarbonFerromagnetism`: `carbon_ferromagnetism`; FP promotes no atom; EP promotes INFINITE_EXT, STITCH_3; tier O0; umbrella 8208 jobs.
- Module 178 `ChiralManyBodyMagnet`: `chiral_many_body_magnet`; FP promotes ETERNAL_FIXEDPOINT; EP promotes MOAT_CROSS, INFINITE_EXT, STITCH_3, INFINITE_STITCH; tier O0; umbrella 8209 jobs.
- Module 179 `NeutronStar`: `neutron_star`; FP promotes TEMPD2; EP promotes BRIDGE_COMM, STITCH_3, TEMPD2, MOAT_BRIDGE_TYPE; tier O0; umbrella 8210 jobs.
- Module 180 `Magnetar`: `magnetar`; FP promotes ZWIND; EP promotes MOAT_CROSS, MOAT_PARITY, BRIDGE_COMM, BRIDGE_EXIST, STITCH_3, WIND_BRIDGE; tier O0; umbrella 8211 jobs.
- Module 181 `HydrogenAtom`: `hydrogen_atom`; FP promotes no atom; EP promotes PRIME_POINT, BRIDGE_COMM, STITCH_3; tier O0; umbrella 8212 jobs.
- Module 182 `InertialConfinementFusion`: `inertial_confinement_fusion`; FP promotes SEQAX, PHI_C; EP promotes PRIME_POINT, BRIDGE_COMM, SEQAX, PHI_C; tier O1; umbrella 8213 jobs.
- Module 183 `AtomicOrbital`: `atomic_orbital`; FP promotes no atom; EP promotes PRIME_POINT, BRIDGE_COMM, STITCH_3; tier O0; umbrella 8214 jobs.
- Module 184 `HolographicBoundary`: `holographic_boundary`; FP promotes HOLOGRAPHIC_STATE, HOLOBOUND, BROADCAST_TRANSCENDENCE, PHI_C, ETERNAL_FIXEDPOINT; EP promotes HOLOGRAPHIC_STATE, HOLOBOUND, BRIDGE_COMM, BROADCAST_TRANSCENDENCE, PHI_C, INFINITE_STITCH, MOAT_BRIDGE_TYPE; tier O1; umbrella 8215 jobs.

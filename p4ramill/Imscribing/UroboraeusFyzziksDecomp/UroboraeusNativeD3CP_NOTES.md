# Uroboraeus native D3 / CP commutator extension

## New module

`UroboraeusNativeD3CP.lean` imports `UroboraeusNativeCPMixing.lean` and
constructs the D3 conjugation action on the three-family matrix space.

## Representation decomposition

The permutation representation on the three families decomposes as
`1 ⊕ 2`.  Consequently its endomorphism representation decomposes as

`End(1 ⊕ 2) ≃ 1^⊕2 ⊕ 1' ⊕ 2^⊕3`.

Thus the 9-dimensional matrix space consists of:

- a 2-dimensional D3-invariant isotypic subspace;
- a 1-dimensional sign-isotypic subspace;
- a 6-dimensional standard-isotypic subspace.

`d3InvariantAverage` and `d3SignAverage` are the ordinary and sign-twisted
six-element Reynolds averages.  The file computes both projections on the
actual native mass commutator `cpMassCommutatorMatrix k` and supplies explicit
closed matrices for the invariant, sign, and standard-isotypic components.

## Exact component formulas

Writing `B` for the invariant component, `A` for the sign component, and `C`
for the standard-isotypic component, the file proves `K = B + A + C` and

- `Tr(B^3) = 1024 i k^3 / 9`;
- `Tr(A^2 B + A B A + B A^2) = -27 i k^3 (k+1)^2`;
- `Tr(A C^2 + C A C + C^2 A) = -45 i k^3 (k+1)(3k-4)`;
- `Tr(B C^2 + C B C + C^2 B) = i k^3 (57k^2 - 366k + 5081)/3`;
- `Tr(C^3) = -i k^3 (387k^2 - 2016k - 11651)/9`.

All other cubic contractions in the full expansion vanish.  The five displayed
terms sum to

`Tr(K^3) = -93 i k^3 (2k^2 - k - 35)`.

## Structural point at the explicit CP witness

At `k = -1`, `A = 0`, even though the native Yukawa `120` coefficient is
`-1` and the down-sector native `120` channel is nonzero.  The nonzero cubic
trace is instead the sum of three contractions:

- invariant cube: `-1024 i / 9`;
- invariant-standard-standard: `-5504 i / 3`;
- standard cube: `-9248 i / 9`.

Their sum is `-2976 i`.  This explicitly distinguishes the sign-isotypic
projection of the *commutator under D3 conjugation* from the alternating
`120` channel of the *Yukawa matrix*.  They are different constructions.

## Build order

```bash
lake env lean UroboraeusMassCommutant.lean
lake env lean UroboraeusNativeMassMixing.lean
lake env lean UroboraeusNativeCPMixing.lean
lake env lean UroboraeusNativeD3CP.lean
```

The available runtime used to prepare this extension does not contain a Lean
or Lake executable.  The file was source-audited and contains no `sorry`,
`admit`, or project-specific `axiom` declarations, but its proof terms have not
been kernel-checked here.

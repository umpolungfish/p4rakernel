# Uroboraeus mass-commutant extension

`UroboraeusMassCommutant.lean` is a standalone Mathlib module implementing the
next family-flavor bridge from the project status document.

## Main results

- `massCommutator_apply` gives the exact entry formula
  `(D_m A - A D_m)ᵢⱼ = (mᵢ - mⱼ) Aᵢⱼ`.
- `commute_iff_preservesMassBlocks` identifies the commutant for arbitrary,
  possibly degenerate, spectra: entries between unequal eigenspaces vanish.
- `commute_iff_diagonal` specializes this to an injective mass spectrum.
- `nonzero_transition_forces_noncommutation` turns any off-diagonal family
  transition between distinct masses into a nonzero commutator.
- `massCommutator_of_symmetric_isAlternating` and
  `massCommutator_of_alternating_isSymmetric` prove the parity exchange of the
  mass commutator: symmetric `10`/`126` data produce an alternating commutator,
  while alternating `120` data produce a symmetric commutator.
- `commute_sum_iff_commute_each_channel` proves that the symmetric and
  alternating channels commute separately whenever their sum commutes with
  the diagonal mass operator.  This holds even for a degenerate spectrum:
  their commutators have opposite transpose parity and cannot cancel.
- `symmetric_alternating_commutant_iff` proves that, for a nondegenerate mass
  spectrum, a commuting sum `S + A` with `S` symmetric and `A` alternating
  satisfies `A = 0` and `S` diagonal.  In the Spin(10) family-channel reading,
  `S` is the combined `10` and `126` contribution and `A` is the `120`
  contribution.
- `nonzero_alternating_channel_forces_yukawa_mass_mixing` is the corresponding
  complex-matrix corollary: a nonzero aggregate alternating channel forces the
  Yukawa operator not to commute with a nondegenerate diagonal family mass
  operator.

## Integration

Place this file beside the existing modules and add
`import UroboraeusMassCommutant` to the top-level `Uroboraeus.lean` after the
flavor/Yukawa matrix modules.  It depends only on Mathlib, so it does not add a
cycle to the existing module graph.

Build command:

```bash
lake env lean UroboraeusMassCommutant.lean
```

The current execution environment has no Lean/Lake executable; this file has
therefore not been kernel-checked in this session.

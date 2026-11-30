# Uroboraeus native 120 / mass mixing / CP bridge

`UroboraeusNativeCPMixing.lean` imports `UroboraeusNativeMassMixing.lean` and
uses the already-defined native Yukawa assembly and Hermitian mass-squared
operators. It does not assign independent substitute matrices as the source
of its CP calculation.

## One-parameter native sector slice

The up/down projections are

```text
up   = (g10,g120,g126) = (-1, 0, -1)
down = (g10,g120,g126) = (-1, k, I),   k : R
```

The charged-lepton and neutrino entries are filled by repeating these two
projections; the CP statement uses the up/down pair only. The real parameter
`k` is exactly the down-sector coefficient multiplying the native alternating
`120` channel.

## Exact mass matrices

The module proves that the native-derived matrices are

```text
Hu = [[17/4, 1/4,  -2],
      [1/4,  17/4, -2],
      [-2,   -2,   9/2]]

Hd = [[17/4,       k/2 + 1/4,       0],
      [k/2 + 1/4, k^2+k+17/4, -4 i k],
      [0,          4 i k,      k^2-k+9/2]]
```

Here `Hu` and `Hd` are not postulated: `native_cpUpMassSquared_eq` and
`native_cpDownMassSquared_eq` prove these are the values of
`nativeSectorMassSquared` for the selected `NativeFourSectorCouplings`.

## Exact CP/mixing bridge

The commutator has the factorization

```text
[Hu,Hd] = k *
  [[0, (k+1-32i)/4, -2k+3-i],
   [(-k-1-32i)/4, -16i, 5+i],
   [2k-3-i, -5+i, 16i]]
```

and the actual matrix trace is proved to be

```text
Tr([Hu,Hd]^3) = -93 i k^3 (2 k^2 - k - 35).
```

Consequences encoded as theorems:

* `nativeCPTrace_eq_zero_of_down120_zero`: removing this down-sector `120`
  projection (`k = 0`) kills the selected CP-odd witness;
* `nativeCPTrace_ne_zero_of_branch_conditions`: the witness is nonzero when
  both displayed scalar factors are nonzero;
* `nativeCPTrace_at_minus_one`: at `k = -1`, the trace is exactly `-2976 i`;
* `nativeCPTrace_ne_zero_forces_mass_mixing`: a nonzero cubic trace forces
  `H_u H_d != H_d H_u`;
* `nativeCPWitness_has_down120` and
  `nativeCPWitness_forces_up_down_mass_mixing`: the explicit witness has a
  nonzero native `120` coefficient and noncommuting up/down mass-squared
  operators.

The result is a controlled existence witness, not a numerical fit. It
establishes the implication on this specified sector slice; it does not claim
that every nonzero `120` coefficient in every possible four-sector projection
necessarily gives CP violation.

## Build

```bash
lake env lean UroboraeusMassCommutant.lean
lake env lean UroboraeusNativeMassMixing.lean
lake env lean UroboraeusNativeCPMixing.lean
```

Add `import UroboraeusNativeCPMixing` after
`import UroboraeusNativeMassMixing` in the root `Uroboraeus.lean` file.

The module contains no `sorry`, `admit`, or project-specific `axiom`
declarations. The current execution environment does not provide Lean/Lake,
so the source has not been kernel-checked here.

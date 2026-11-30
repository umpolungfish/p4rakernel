# Uroboraeus native Yukawa / mass-mixing extension

`UroboraeusNativeMassMixing.lean` specializes the general mass-commutant
formalization to the exact Yukawa texture derived from the native carrier.
It imports `UroboraeusMassCommutant.lean` and adds the four-sector mass-squared
layer.

## Native channel matrix

For sector weights `(g10, g120, g126)`, the definitions `nativeSymmetricChannel`
and `nativeAlternatingChannel` split the native-carrier matrix into the
symmetric `10 ⊕ 126` part and alternating `120` part:

```text
S = [[-2*g126, 0,        g10/2],
     [0,        -2*g126, g10/2],
     [g10/2,    g10/2,   -2*g126]]

A = [[0, 0,       0],
     [0, 0,      -g120],
     [0, g120,    0]]

Y = S + A
  = [[-2*g126, 0,          g10/2],
     [0,        -2*g126,   g10/2-g120],
     [g10/2,    g10/2+g120, -2*g126]]
```

The file proves the symmetry/alternation properties, the nine-entry matrix
identity, and the exact nondegenerate-mass commutant criterion:

```text
[D_m, Y] = 0  iff  g120 = 0 and g10 = 0.
```

The `g126` term is diagonal in this carrier-derived texture.  Therefore a
nonzero `10` or `120` coefficient separately forces a nonzero commutator for
pairwise distinct family masses.

## Four sectors and mass-squared operators

`NativeFourSectorCouplings` packages independent weights for the four Dirac
sectors. `NativeSector` indexes them as `up`, `down`, `chargedLepton`, and
`neutrino`. The functions `nativeYukawa` and `nativeSectorMassSquared` define

```text
Y_f = nativeYukawa W f
H_f = Y_f * Y_fᴴ.
```

`YuNative`, `YdNative`, `YeNative`, `YnuNative` and `HuNative`, `HdNative`,
`HeNative`, `HnuNative` are the named sector specializations.  Each `H_f` is
proved Hermitian.

## Mass-basis commutator theorem

For a unitary basis matrix `U` (the proof uses `U * Uᴴ = 1`) and an eigenvalue
function `m` satisfying

```text
Uᴴ * H_f * U = diagonal m,
```

the theorem `nativeMassSquared_commutes_iff_preservesMassBlocks` establishes

```text
H_f * H_g = H_g * H_f
  iff PreservesMassBlocks m (Uᴴ * H_g * U).
```

This holds with degenerate eigenvalues: mixing inside a degenerate eigenspace
is allowed, while transitions between unequal eigenvalues must vanish.  The
simple-spectrum specialization `nativeMassSquared_commutes_iff_diagonal`
shows that the transformed `H_g` must be diagonal.  Since `f` and `g` are
arbitrary elements of `NativeSector`, these theorems cover all 16 ordered
pairs of the four sectors.

## Build and integration

Place this module next to `UroboraeusMassCommutant.lean` and build in order:

```bash
lake env lean UroboraeusMassCommutant.lean
lake env lean UroboraeusNativeMassMixing.lean
```

Add `import UroboraeusNativeMassMixing` to `Uroboraeus.lean` after
`import UroboraeusMassCommutant`.

The native matrix definition in this extension is the exact nine-entry
formula already proved for `nativeCarrierSectorYukawa` in
`UroboraeusCarrierPhysics.lean`. This module keeps its mass-commutant
specialization standalone and uses its own `NativeFourSectorCouplings`
container, so no source-specific field names from the carrier module are
assumed.

No `sorry`, `admit`, or project-specific `axiom` declarations are used. The
current runtime has no Lean/Lake executable, so these declarations have not
been kernel-checked here.

import Init.Paraconsistent

/-! Shim: user-facing paraconsistent kernel module.

    The p4rakernel toolchain now ships this development natively as
    `Init.Paraconsistent` (same root `Paraconsistent` namespace, same Belnap
    carrier with explosion disabled at the kernel level). The standalone copy
    here redeclared `Paraconsistent.Belnap` and collided with the toolchain
    module during the `Imscribing.Paraconsistent` umbrella merge
    ("environment already contains
    'Paraconsistent.instInhabitedBelnap.default'"). Importing `Init.Paraconsistent`
    provides the native kernel; `open Paraconsistent` and `open Paraconsistent.Belnap`
    resolve exactly as this module's former header prescribed. -/

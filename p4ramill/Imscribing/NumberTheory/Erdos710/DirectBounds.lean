import Imscribing.NumberTheory.Erdos710.Unified

/-! Shim: the direct-arithmetic core (`HasDivisibleDistinctTuple`, `f`, the
    linear and ratio lower bounds, and the eventual `9/8` certificate) lives in
    `Imscribing.NumberTheory.Erdos710.Unified`, whose public declarations are a
    superset of this module's former content. This module re-exports it at the
    path `Imscribing.NumberTheory.Erdos710.DirectBounds`.

    The previous standalone copy redeclared seven public names of the
    `Erdos710` namespace and broke the `Imscribing.NumberTheory.Erdos710`
    umbrella merge ("environment already contains 'Erdos710.f'"). Its full
    text, including the three private `multiple_*_or_large` lemmas, is
    preserved in git history. -/

import Imscribing.Registers.Algebra

/-! Shim: `IG_Algebra.lean` was a byte-identical copy of `Algebra.lean`
    (the IG algebra development in namespace `Imscribing.Primitives`).
    The duplicate declarations broke the `Imscribing.RegistersAll` and
    `Imscribing` umbrella merges ("environment already contains" errors),
    so this module now re-exports the canonical copy at the
    `Imscribing.Registers.IG_Algebra` path. -/

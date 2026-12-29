import Imscribing.MillenniumParaconsistent.ParaconsistentYM

/-! Shim: `Registers/ParaconsistentYM.lean` duplicated the canonical paraconsistent
    Millennium kernel module `Imscribing.MillenniumParaconsistent.ParaconsistentYM`
    (namespace `Millennium.Paraconsistent.YM`). The copies were byte-identical. The duplicate
    declarations broke the `Imscribing.RegistersAll` and `Imscribing`
    umbrella merges ("environment already contains" errors), so this module
    now re-exports the canonical copy at the `Imscribing.Registers.ParaconsistentYM`
    path. -/

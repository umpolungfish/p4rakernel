import Imscribing.MillenniumParaconsistent.ParaconsistentRH

/-! Shim: `Registers/ParaconsistentRH.lean` duplicated the canonical paraconsistent
    Millennium kernel module `Imscribing.MillenniumParaconsistent.ParaconsistentRH`
    (namespace `Millennium.Paraconsistent.RH`). The copies were byte-identical. The duplicate
    declarations broke the `Imscribing.RegistersAll` and `Imscribing`
    umbrella merges ("environment already contains" errors), so this module
    now re-exports the canonical copy at the `Imscribing.Registers.ParaconsistentRH`
    path. -/

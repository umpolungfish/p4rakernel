import Imscribing.MillenniumParaconsistent.ParaconsistentNS

/-! Shim: `Registers/ParaconsistentNS.lean` duplicated the canonical paraconsistent
    Millennium kernel module `Imscribing.MillenniumParaconsistent.ParaconsistentNS`
    (namespace `Millennium.Paraconsistent.NS`). The copies were byte-identical. The duplicate
    declarations broke the `Imscribing.RegistersAll` and `Imscribing`
    umbrella merges ("environment already contains" errors), so this module
    now re-exports the canonical copy at the `Imscribing.Registers.ParaconsistentNS`
    path. -/

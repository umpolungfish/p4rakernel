import Imscribing.MillenniumParaconsistent.ParaconsistentHodge

/-! Shim: `Registers/ParaconsistentHodge.lean` duplicated the canonical paraconsistent
    Millennium kernel module `Imscribing.MillenniumParaconsistent.ParaconsistentHodge`
    (namespace `Millennium.Paraconsistent.Hodge`). The copies were byte-identical. The duplicate
    declarations broke the `Imscribing.RegistersAll` and `Imscribing`
    umbrella merges ("environment already contains" errors), so this module
    now re-exports the canonical copy at the `Imscribing.Registers.ParaconsistentHodge`
    path. -/

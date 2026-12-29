import Imscribing.MillenniumParaconsistent.ParaconsistentOPN

/-! Shim: `Registers/ParaconsistentOPN.lean` duplicated the canonical paraconsistent
    Millennium kernel module `Imscribing.MillenniumParaconsistent.ParaconsistentOPN`
    (namespace `Millennium.Paraconsistent.OPN`). The copies were byte-identical. The duplicate
    declarations broke the `Imscribing.RegistersAll` and `Imscribing`
    umbrella merges ("environment already contains" errors), so this module
    now re-exports the canonical copy at the `Imscribing.Registers.ParaconsistentOPN`
    path. -/

import Imscribing.MillenniumParaconsistent.ParaconsistentBSD

/-! Shim: `Registers/ParaconsistentBSD.lean` duplicated the canonical paraconsistent
    Millennium kernel module `Imscribing.MillenniumParaconsistent.ParaconsistentBSD`
    (namespace `Millennium.Paraconsistent.BSD`). The two copies differed only by `decide` vs `native_decide` in three proofs;
    the canonical side uses `decide`. The duplicate
    declarations broke the `Imscribing.RegistersAll` and `Imscribing`
    umbrella merges ("environment already contains" errors), so this module
    now re-exports the canonical copy at the `Imscribing.Registers.ParaconsistentBSD`
    path. -/

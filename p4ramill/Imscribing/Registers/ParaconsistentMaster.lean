import Imscribing.MillenniumParaconsistent.ParaconsistentMaster

/-! Shim: `Registers/ParaconsistentMaster.lean` duplicated the canonical paraconsistent
    Millennium kernel module `Imscribing.MillenniumParaconsistent.ParaconsistentMaster`
    (namespace `Millennium.Paraconsistent.Master`). The canonical side carries the full kernel content (the `cycle`/`encoded_barriers_are_B`
    development); three copy-only declarations (`cycle_idempotent_on_gluts_and_null`,
    `all_millennium_barriers_are_dialetheias`, `kernel_accepts_all_proofs`) had no
    consumers outside this copy and are dropped with it. The duplicate
    declarations broke the `Imscribing.RegistersAll` and `Imscribing`
    umbrella merges ("environment already contains" errors), so this module
    now re-exports the canonical copy at the `Imscribing.Registers.ParaconsistentMaster`
    path. -/

import Imscribing.Registers.DickeSectors

/-! Shim: `YangMills/Dicke.lean` duplicated the Dicke-sector development of
    `Registers/DickeSectors.lean` (namespace `Dicke`: the fourteen declarations
    `wt`, `sector`, `card_sector`, `dicke`, `ip`, `inv_sqrt_mul_self`, `ip_dicke`,
    `IsSymm`, `symmSubspace`, `wt_perm`, `dicke_symm`, `exists_perm`,
    `IsSymm.eq_of_wt`, `span_dicke_eq_symm`, with identical signatures and
    proofs). The duplicate declarations broke the `Imscribing` umbrella merge
    ("environment already contains" errors). The canonical copy carries the
    fuller documentation, so this module now re-exports it at the
    `Imscribing.YangMills.Dicke` path. -/

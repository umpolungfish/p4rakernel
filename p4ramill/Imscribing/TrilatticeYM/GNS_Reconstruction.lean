import Imscribing.TrilatticeYM.GNSReconstruction

/-! Shim: `GNS_Reconstruction.lean` duplicated the GNS reconstruction
    development of `GNSReconstruction.lean` (namespace
    `Imscribing.TrilatticeYM.GNSReconstruction`: `crystal_cardinality`,
    `crystal_cardinality_factorization`, `ReflectionPositiveSystem`,
    `TransferSystem`, `GapSystem`, `gns_spectral_mass_gap_positive`,
    `gns_hamiltonian_gap_bound`, `gns_hamiltonian_gap_strictly_positive`,
    with identical statements). The canonical file is a strict superset: it
    adds the unconditional GNS physical bridge (`GapSystem.toPhysical`,
    `gns_unconditional_physical_gap`) on top of
    `Imscribing.TrilatticeYM.UnconditionalMassGap`. The duplicate
    declarations broke the `Imscribing.TrilatticeYM` and `Imscribing`
    umbrella merges ("environment already contains" errors), so this module
    now re-exports the canonical copy at the
    `Imscribing.TrilatticeYM.GNS_Reconstruction` path. -/

import Imscribing.Registers.SICZetaLemniscate

/-! Shim: the `ZetaSICDualFrame` development (analytic SIC value, tetrahedral
    and ququart dual Gram matrices, banked-weight enclosing repair, and the
    Log-Lemniscate `L2` void compactification with the k-petal rose centroid
    theorem) lives in `Imscribing.Registers.SICZetaLemniscate`, which declares
    the full namespace `Imscribing.Millennium.ZetaSICDualFrame` as a superset of
    this module's former content. This module re-exports it at the
    `Imscribing.Millennium.ZetaSICDualFrame` path so every existing importer
    keeps resolving the same names.

    The former standalone copy duplicated 44 declarations and broke the
    `Imscribing.Paraconsistent` umbrella merge ("environment already contains
    'Imscribing.Millennium.ZetaSICDualFrame.strandedWord'"). -/

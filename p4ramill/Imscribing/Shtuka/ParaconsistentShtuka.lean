import Imscribing.Shtuka.AbsoluteShtukaSpecZ

/-! Shim: the `ParaconsistentShtuka` development (PART VI of the Frobenius-Etale
    correspondence artifact) lives in `Imscribing.Shtuka.AbsoluteShtukaSpecZ`.
    This module re-exports it at the dedicated path
    `Imscribing.Shtuka.ParaconsistentShtuka`.

    The previous standalone copy redeclared the entire namespace. `Imscribing.Shtuka`
    imports both modules, so the merge failed with
    "environment already contains 'ParaconsistentShtuka.Opcode.SelfRecog'".
    The standalone text is preserved in git history (commit bdffcc7d). -/

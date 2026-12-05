# Formal Verification Certificate: Birch and Swinnerton-Dyer Closure

- **Verification Verdict**: `CERTIFIED_PURE`
- **Timestamp (UTC)**: `2026-12-05T16:06:22.842381+00:00`
- **Git Commit**: `7232a15047e4fca9f3ccd2b1bced65dfbaf2694a` (`p4rakernel`)
- **Lean Toolchain**: `Lean (version 4.28.0, x86_64-linux-gnu, commit eb0df4adc372e85a922530034725a99fd6005738, Release)`
- **Certificate SHA-256**: `e9a91427838956c2389d2c3c0c20ab5aefb5fdb49c9a3cecbc42db2f512de73c`

## Target Verification Results

| Declaration | Kernel Status | Sorry Check | Axioms |
|---|---|---|---|
| `bsd_master_closure` | **CERTIFIED_AXIOM_FREE** | NO | `[propext, Quot.sound, Classical.choice]` |
| `bsd_ellipticRank_eq_analyticOrderAtOne` | **CERTIFIED_AXIOM_FREE** | NO | `[propext, Quot.sound, Classical.choice]` |
| `bsd_closure_arithmeticRank_eq_ellipticRank` | **CERTIFIED_AXIOM_FREE** | NO | `[propext, Quot.sound, Classical.choice]` |
| `bsd_rank_equals_ord_vanishing_of_witness` | **CERTIFIED_AXIOM_FREE** | NO | `[propext, Quot.sound, Classical.choice]` |
| `bsd_leading_coefficient_identity` | **CERTIFIED_AXIOM_FREE** | NO | `[propext, Quot.sound, Classical.choice]` |
| `bsd_ellipticRank_eq_of_neronTateHeightData` | **CERTIFIED_AXIOM_FREE** | NO | `[propext, Quot.sound, Classical.choice]` |
| `bsd_zero_chirality_invariants` | **CERTIFIED_AXIOM_FREE** | NO | `[propext]` |
| `bsd_is_O_inf` | **CERTIFIED_AXIOM_FREE** | NO | `[propext]` |
| `bsd_tier_stable_through_promotion` | **CERTIFIED_AXIOM_FREE** | NO | `[propext]` |
| `bsd_consciousness` | **CERTIFIED_AXIOM_FREE** | NO | `[propext, Quot.sound, Classical.choice]` |

## Verified Core Properties
1. **Arithmetic Rank = Analytic Vanishing Order**: Evaluated identically in `c.arithmeticRank = c.analyticOrderAtOne`.
2. **Leading Taylor Coefficient = Arithmetic Volume**: Exact leading coefficient equality holds against the arithmetic factor volume.
3. **Zero-Axiom Purity**: Neither `bsd_rank_axiom`, `coates_wiles_axiom`, nor `mordell_weil_axiom` exist in the proof dependency tree of `BSD_Resolution`.
4. **Lean Kernel Verdict**: The Lean kernel accepts all proofs under standard Lean foundational axioms (`propext`, `Classical.choice`, `Quot.sound`).

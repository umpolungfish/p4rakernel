# Axiom audit — general-stark-theorem-lean4

Verified 2026-12-12 against the stock chain (`leanprover/lean4:v4.28.0`,
pristine Mathlib `8f9d9cff`). `lake build Imscribing`: **8114 jobs, 0 errors**.

## Coverage

Every theorem defined in every one of the 87 files under `Imscribing/` now
has a `#print axioms` line in its own file:

- **1,960 theorems printed** (1,872 public, 88 private), via 1,968
  `#print axioms` lines (the 5 pre-existing audit files already carried a
  few; their full theorem sets are now covered too).
- 85 of 87 files carry prints. The remaining 2 (`Algebra.lean`,
  `Primitives/Catalog.lean`) define no theorems and carry a
  definition-only note instead.

Method: full environment enumeration over the built `Imscribing` oleans
(a `Lean.CollectAxioms` walk with memoization, one row per `thmInfo`
constant, attributed to its declaring module). Of 3,889 total `thmInfo`
constants, 1,929 are generator-made auxiliaries (`_proof_*`, `eq_*`,
`.match_*`, `injEq`, `sizeOf_spec`, …); those are not printed individually
since the user-named theorems they belong to are.

## Footprint summary

- `propext`, `Classical.choice`, `Quot.sound`: the standard triple carried
  by the overwhelming majority (1,618 / 1,314 / 1,355 of the 1,872 public theorems respectively; private theorems are within the same sets).
- `Lean.ofReduceBool`, `Lean.trustCompiler`: 256 theorems (norm_num /
  decide closures). Standard, not assumed.
- **No `sorryAx` anywhere.** No `sorry`/`admit` in term position in any file
  (occurrences are comments and the English word "admits").
- Beyond the standard five, the only axioms anything depends on are the
  **15 explicitly declared axioms** below.

## The 15 explicitly declared axioms (the only nonstandard footprint)

`Imscribing/Millennium/SIC_POVM_Stark.lean` (10, the Stark-to-SIC interface
axioms):

- `Fd_exists`, `Kd_exists`, `GalKd`, `GalKd_act`, `StarkUnit`,
  `Embeddings`, `zauner_aut`, `zauner_correspondence`,
  `equiangular_from_stark_axiom`, `norm_of_normalized_axiom`

`Imscribing/IGFunctor.lean` (1):

- `igProtoCopy_isDagger`

`Imscribing/IGMorphism.lean` (4):

- `paralogical_dagger`, `paralogical_dagger_depth`, `paralogicalLift`,
  `paralogicalLift_depth`

16 public theorems depend on them (plus their generator-made auxiliaries).
Every other theorem in the library is within the standard five
(`propext`, `Classical.choice`, `Quot.sound`, `Lean.ofReduceBool`,
`Lean.trustCompiler`).

Public theorems with a nonstandard footprint:

| Module | Theorem | Extra axioms |
|---|---|---|
| Imscribing.IGFunctor | igProtoMu_depth | igProtoCopy_isDagger, paralogical_dagger, paralogical_dagger_depth |
| Imscribing.IGMorphism | litanyProtocol_lift_depth | paralogicalLift, paralogicalLift_depth |
| Millennium.ClinkStarkBridge | ob3ect_translation_executes | Embeddings, GalKd, GalKd_act, Kd_exists, StarkUnit, norm_of_normalized_axiom, zauner_aut, zauner_correspondence |
| Millennium.ClinkStarkBridge | sic_2048_via_welch | (same 8) |
| Millennium.ClinkStarkBridge | sic_via_stark_welch | (same 8) |
| Millennium.ClinkStarkBridge | uroboraeus_final_capstone | (same 8) |
| Millennium.SIC_POVM_Stark | equiangular_from_stark | Embeddings, GalKd, GalKd_act, Kd_exists, StarkUnit, equiangular_from_stark_axiom |
| Millennium.SIC_POVM_Stark | norm_of_normalized | Embeddings, GalKd, GalKd_act, Kd_exists, StarkUnit, norm_of_normalized_axiom |
| Millennium.SIC_POVM_Stark | sic_povm_exists_via_stark | Embeddings, GalKd, GalKd_act, Kd_exists, StarkUnit, equiangular_from_stark_axiom, norm_of_normalized_axiom |
| Millennium.ZaunerTransportMap | dialetheic_fiducial_paradox | Embeddings, GalKd, GalKd_act, Kd_exists, StarkUnit, equiangular_from_stark_axiom, norm_of_normalized_axiom |
| Millennium.ZaunerTransportMap | equiangularity_reconciliation | (same 7) |
| Millennium.ZaunerTransportMap | open_plank_characterization | (same 7) |
| Millennium.ZaunerTransportMap | stark_implies_sic_2048 | (same 7) |
| Millennium.ZaunerTransportMap | transport_equivalent_to_zauner | (same 7) |
| Millennium.ZaunerTransportMap | zauner_correspondence_2048 | (same 7) |
| Millennium.ZaunerTransportMap | zauner_transport_theorem | (same 7) |

(Theorem names above drop the `Imscribing.Millennium.` / `Millennium.`
namespace prefix where the module column already carries it; the source
files print the full names.)

## Reproducing

```bash
cd general-stark-theorem-lean4
lake build Imscribing   # stock chain: leanprover/lean4:v4.28.0, pristine Mathlib
grep "depends on axioms" <build log>
```

Per-file footprints print during the build. The full enumeration behind
this document was an environment walk over the built oleans
(`env.constants.fold` + `getModuleIdxFor?` per constant +
`Lean.collectAxioms` equivalent), one row per theorem, attributed to its
declaring module.

# Imscribing organization proposal

Measured 2026-02 census of `/home/mrnob0dy666/imsgct/p4rakernel/p4ramill/Imscribing`.
Every number below is from the live tree, not memory.

## Diagnosis

The library root holds **7.6 GB / ~3.43M lines / ~11,800 `.lean` files**, and the
numbers decompose into three kinds of content that are currently commingled:

1. **Verified mathematics** (the actual payload): `Millennium` (12M, the Stark
   resolution and friends), `YangMills` (3.4M), `ABC_*` (46 flat files + docs),
   `Erdos710*` (9), `NS_*` (7), `Perron*`, `Shtuka`, `TrilatticeYM`,
   `Uroboraeus*`, `Paraconsistent`, `Primitives`, `Quantum`, `NumberTheory`, ...
2. **Generated artifacts**: `Ob3ects` holds 1,920 machine-generated scaffolds
   (33M), each individually enumerated in `lakefile.toml` (~1,900 glob lines of
   the ~1,383-entry list). `Ob3ects/GateCheck` too.
3. **An embedded foreign project**: `BealProof` (8,768 files) is its own lake
   project with its own `.git` and `.lake`. Its actual source is 944K; the
   7.5G is `BealProof/.lake` build artifacts. `lakefile.toml` line 245 globs
   `"Imscribing.BealProof"`, so the parent build descends into the nested
   project. `Imscribing/AxiomAudit.lean` is the only file importing it.

Aggravating facts:

- `lakefile.toml` carries a **hand-maintained explicit glob list** (~1,383
  entries) with duplicates (`Imscribing.NS_Reentry` x2,
  `Imscribing.Erdos710_asymptotic` x2) and commented-out entries
  (`ErdosSzekeres`, `Erdos710_lower`). This list is the single coupling point;
  every reorganization proposal must route through it. Four backup copies of
  the lakefile sit at the repo root (`.bak`, `.bkp`, `.bkp2`,
  `.pre-stark-docs-backup`).
- **324 `.lean` files sit flat at the top level** with inconsistent naming:
  PascalCase clusters (`ABC_*` x46, `Erdos710*`, `NS_*`, `CLINK_*`) mixed with
  lowercase strays (`test1.lean`, `rb_recoil_alpha.lean`, `cs_recoil_alpha.lean`,
  `at_home_zpe_scaffold.lean`, `stable_nuclear_fusion_scaffold1.lean`,
  `gravity_standard_model_unification*.lean`, ...).
- **40 junk files** (`.bak`, `.zip`, `.bkp*`) inside the library, two `.so`
  binaries (`CircumPunctum.so`, `GodelOntological.so`), and stray top-level
  directories (`Classic`, `OrbitFixedPoint89`) that are not lean libs.
- 37 non-lean top-level files (`.md`/`.json`/`.txt`) where the `.md` docs
  belong with their program directories (the `ABC_*.md` docs sit beside the
  `ABC_*.lean` files instead of in a directory).

## Proposal### Phase 0: Purge (no import changes, no risk)

- Delete the 40 `.bak`/`.zip`/`.bkp*` files inside `Imscribing` (git history
  keeps them). Keep exactly one lakefile backup, and move it out of the repo
  root or rely on git.
- Move `CircumPunctum.so` and `GodelOntological.so` out of the library root to
  a top-level `artifacts/` directory; binaries do not belong in a `lean_lib`
  root.
- Decide the fate of `Classic/` and `OrbitFixedPoint89/` (stray directories,
  not globbed as libs): either adopt them as proper modules or move them to
  `attic/`.

### Phase 1: Demote BealProof (reclaims 7.5 GB)

`BealProof` is a foreign lake project living inside the library.

1. Remove the `"Imscribing.BealProof"` glob from `lakefile.toml` (line 245).
2. `AxiomAudit.lean` is the only importer. Split the BealProof audit section
   into its own module built by BealProof's own lake project, or keep a thin
   stub in `AxiomAudit` that does not import it.
3. Either delete `BealProof/.lake` (it rebuilds on demand) or move the whole
   project to `p4rakernel/beal-proof`, a sibling of `p4ramill`. The parent
   library should never contain a nested `.lake`.

Result: `Imscribing` drops from 7.6 GB to ~100 MB and the file census from
~11,800 to ~3,000.

### Phase 2: Quarantine generated artifacts (Ob3ects)

1,920 machine-generated scaffolds are individually globbed. Replace the ~1,900
explicit `Imscribing.Ob3ects.*` glob lines with the single directory glob
`"Imscribing.Ob3ects"` (a Lake glob, no per-file listing). Better still, since
`Ob3ects` is pipeline output rather than authored mathematics, move it out of
the default build: the pipeline's native home is `/home/mrnob0dy666/ob3ect/digital/`, or keep
it in-tree under a separate `lean_lib` that is not a `defaultTargets` member.
Only five real files import Ob3ects today (`Primitives/Types/*` x3,
`Millennium/Clay_*` x2); audit those imports first and stub or relocate them
if the quarantine route is chosen.

Result: `lakefile.toml` shrinks from ~1,383 glob lines to well under 100.### Phase 3: Group the flat top level

The 324 flat `.lean` files cluster cleanly by program. Move each cluster into
a directory and move its docs with it:

| Current (flat) | Target directory | Notes |
|---|---|---|
| `ABC_*.lean` + `ABC_*.md` + `ABC_Spectral_readings.json` (46) | `Imscribing/ABC/` | one program, one directory, docs inside |
| `Erdos710*.lean` (9) | `Imscribing/NumberTheory/Erdos710/` | the `Perron*` files are its chain: keep them together or under the same parent |
| `NS_*.lean` (7) + `NS_Reentry` etc. | `Imscribing/NS/` | the Navier-Stokes program |
| `CLINK_*.lean` (3) | `Imscribing/CLINK/` | |
| `IUTT*.lean`, `IUTT*.md` | `Imscribing/IUTT/` | |
| `gravity_*.lean`, `hbar_angular_momentum.lean`, `fine_structure_constant_l9.lean`, `rb_recoil_alpha.lean`, `cs_recoil_alpha.lean`, `stable_nuclear_fusion_scaffold1.lean`, `at_home_zpe_scaffold.lean`, `perfect_cuboid.lean`, `cuboid_lift.lean` | `Imscribing/Physics/` | the lowercase strays; give them PascalCase names on the move |
| remaining one-off verified results (`Idempotent*`, `Prime*`, `WitnessedClosure`, `SeparableNoGo`, `Vox*`, ...) | nearest existing themed dir (`NumberTheory/`, `Quantum/`, `Vox/`, `IMASM/`) or a new `Imscribing/Registers/` | |

Conventions to fix in writing:

- **One directory per named program.** A program is a directory with its own
  `README.md`, its `.lean` modules, and its `.md` writeups.
- **PascalCase module names** inside directories; the lowercase strays are
  renamed on the move (`test1.lean` gets deleted or named).
- `Imscribing/docs/` stays the home for cross-program documents
  (`AXIOM_AUDIT.md`, `IMPLICATIONS.md`, `SHINTANI_TOWER.md`, and this proposal).
- `Imscribing.lean` at the root becomes a generated import spine (see Phase 4).

### Phase 4: Regenerate the lakefile from the tree, not from memory

The ~1,383 hand-listed globs are the maintenance failure mode: files move,
globs rot, duplicates accumulate (`NS_Reentry` x2, `Erdos710_asymptotic` x2),
commented-out entries (`ErdosSzekeres`, `Erdos710_lower`) leave dead claims in
the config. After Phases 1–3:

1. Replace per-file globs with **directory-level globs** per program:
   `Imscribing.ABC`, `Imscribing.Millennium`, `Imscribing.YangMills`,
   `Imscribing.Shtuka`, ... plus an explicit short tail for stragglers.
2. Write a validation script (checked into the repo, runnable via
   `run_command` or `lean_kernel`) that cross-checks globs against files on
   disk and reports both orphans (glob with no file) and un-globbed files
   (file with no glob). Regenerate the list with it; never hand-edit again.
3. Record a `sorry` baseline: 28 top-level files currently contain the string
   `sorry`. Run `lean_kernel sorry-hunt` before and after the reorganization
   so the move cannot silently add or hide a `sorry` (mu∘delta discipline:
   every move must be verified against the pre-move census).### Phase 5: Migration mechanics (the μ∘δ discipline)

- Move with `git mv` so history follows every file.
- Rewrite imports with a scripted `sed` pass across the whole repo, then
  rebuild per directory with `lean_kernel build <module>` after each phase,
  never once at the end.
- Order matters: Phases 0 and 1 are independent wins (purge + 7.5 GB reclaim)
  and touch almost nothing; do them first. Phase 2 is the biggest lakefile
  simplification. Phase 3 and 4 go together, since every move must land in the
  regenerated glob list in the same change.

## Target shape

```
p4rakernel/
  beal-proof/               <- demoted: own .git + .lake, own build
  p4ramill/
    lakefile.toml           <- directory-level globs + short explicit tail,
                              generated/validated by script
    Imscribing/
      Imscribing.lean       <- import spine
      ABC/                  <- 46 ABC_* lean + md + json
      NS/  CLINK/  IUTT/  Physics/
      Millennium/           <- unchanged (already organized; the payload)
      YangMills/  Shtuka/  TrilatticeYM/  Paraconsistent/  Primitives/
      NumberTheory/  Quantum/  Vox/  IMASM/  ...
      Registers/            <- residual one-off verified results
      docs/                 <- cross-program documents, this proposal
```

Expected end state: `Imscribing` ~100 MB of authored Lean, lakefile under 100
glob lines, zero nested `.lake`/`.git`, zero `.bak`/`.zip`/`.so` in the
library, `sorry` census unchanged from baseline.

## What this proposal deliberately does NOT do

- It does not touch the mathematics. No file's content changes in Phases 0–2;
  Phase 3 changes paths and module names only.
- It does not merge `MillenniumParaconsistent` into `Paraconsistent`, nor
  `AbsoluteShtuka` into `Shtuka`, nor `UroboraeusFyzziksDecomp` into
  `Uroboraeus`. Those merges are semantic questions about the corpus and need
  the ⊙chestrator's call; the directory listing alone does not settle them.
- It does not decide the `Ob3ects` import audit (`Primitives/Types/*`,
  `Millennium/Clay_*`): if those imports are load-bearing for verified
  results, Ob3ects stays globbed (still as one directory glob); if not, it
  leaves the build entirely.
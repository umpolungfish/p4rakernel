# Prima Logica and append-only unfolding template

`PrimaLogicaKernelIndependentTemplate.lean` is an integrated example over the canonical modules. It imports `PrimaLogica` for the `Sixteen3` carrier, information, truth, and constructivity orders, re-entry, and split/fuse maps. It imports `AppendOnlyUnfolding` for winding phases, process state, frames, and append-only history. It defines no duplicate carrier or process state.

## Imports and namespace

The template imports:

```lean
import Imscribing.FiveLatticeConstructs.PrimaLogica
import Imscribing.FiveLatticeConstructs.AppendOnlyUnfolding
```

Its example declarations live in `Imscribing.FiveLatticeConstructs.PrimaLogicaKernelIndependentTemplate`. Open the two module namespaces there, or qualify names when a larger development has collisions.

## Reuse the canonical carrier

Use `Sixteen3`, `state`, `void`, `onlyN`, `onlyT`, `onlyF`, and `total` from `PrimaLogica`. Keep all order readings on this same carrier: `leI`, `leTruth`, and `leConstructivity`. The module also supplies `wind`, `inc`, `delta`, and `mu`.

For core laws, apply the existing theorems directly:

```lean
theorem split_fuse_returns (x : Sixteen3) : mu (delta x) = x :=
  mu_delta x

theorem information_step (x : Sixteen3) : leI x (wind x) = true :=
  wind_information_monotone x
```

The full template also demonstrates the noncommutative re-entry law with `inc_noncommutative` and the fixed total state with `inc_total_fixed`.

## Model the append-only process

Use `ProcessState` from `AppendOnlyUnfolding`. Its fields are a `Sixteen3` carrier, a `WindingState`, and a `List Frame`. A frame stores its winding phase, source carrier, and `delta` split. `advance` applies `wind`, advances the phase, and appends the frame generated from the current carrier.

The template's starting process is:

```lean
def start : ProcessState := ⟨void, ⟨.p00, 0⟩, []⟩
```

Reuse `advance_preserves_information`, `advance_history`, `frame_reassembles`, and `advance_ne_self` for one-step results. A process state changes at `total` because its winding state and history continue to advance even when the carrier remains fixed.

For finite runs, use `run` and the established lemmas `run_step_strict`, `run_step_information`, `run_history_length`, `run_four_starts_new_winding`, `run_four_carrier_total`, and `run_from_total_carrier`. The template combines these to show that four steps reach `total`, complete one winding, append four frames, and keep later total-carrier runs at `total`.

## Proof and build checks

Use `rfl` for definitional equalities, `decide` for closed finite cases, constructor cases for finite Boolean carriers, and induction for lists and run lengths. Reuse module theorems before unfolding definitions. The template has no `sorry` or `admit` and prints the axioms used by its named results.

Compile the file from `p4rakernel/p4ramill` with:

```sh
lake env lean Imscribing/Paraconsistent/PrimaLogicaKernelIndependentTemplate.lean
```

Build the integrated construct suite with:

```sh
lake build Imscribing.FiveLatticeConstructs
```

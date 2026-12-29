import Imscribing.FiveLatticeConstructs.PrimaLogica
import Imscribing.FiveLatticeConstructs.AppendOnlyUnfolding

/-!
# Prima Logica with append-only unfolding

This template uses the canonical `Sixteen3` carrier, three order readings,
re-entry map, and split/fuse maps from `PrimaLogica`. It uses
`AppendOnlyUnfolding` for winding phases, process states, and append-only frame
history. It defines no second carrier or process model.

Replace the example declarations in this namespace with the development's
states and predicates. Reuse the imported definitions and proved process lemmas.
-/

namespace Imscribing.FiveLatticeConstructs.PrimaLogicaKernelIndependentTemplate

open Imscribing.FiveLatticeConstructs.PrimaLogica
open Imscribing.FiveLatticeConstructs.AppendOnlyUnfolding

/-! ## Canonical carrier -/

-- The information walk is monotone on the canonical carrier.
theorem information_step (x : Sixteen3) : leI x (wind x) = true :=
  wind_information_monotone x

-- The split/fuse pair returns the original carrier.
theorem split_fuse_returns (x : Sixteen3) : mu (delta x) = x :=
  mu_delta x

-- Re-entry is noncommutative and totality is fixed.
theorem reentry_order_matters : inc onlyT onlyF ≠ inc onlyF onlyT :=
  inc_noncommutative

theorem total_is_reentry_fixed : inc total total = total :=
  inc_total_fixed

/-! ## One append-only process -/

def start : ProcessState := ⟨void, ⟨.p00, 0⟩, []⟩

-- Every frame stores the exact source and its canonical split.
theorem frame_split_reassembles (phase : WindingPhase) (x : Sixteen3) :
    mu (unfoldFrame phase x).split = x :=
  frame_reassembles phase x

-- One transition preserves information and extends history by one frame.
theorem step_preserves_process_order (p : ProcessState) :
    ProcessLe p (advance p) :=
  advance_preserves_information p

theorem step_appends_current_frame (p : ProcessState) :
    (advance p).history =
      p.history ++ [unfoldFrame p.winding.phase p.carrier] :=
  advance_history p

theorem step_changes_process_even_at_total (history : List Frame) :
    advance ⟨total, ⟨.p00, 0⟩, history⟩ ≠ ⟨total, ⟨.p00, 0⟩, history⟩ :=
  total_is_not_terminal history

/-! ## Finite-run results -/

theorem four_steps_reach_total : (run 4 start).carrier = total := by
  exact run_four_carrier_total start

theorem four_steps_complete_one_winding :
    (run 4 start).winding = ⟨.p00, 1⟩ := by
  exact run_four_starts_new_winding start rfl

theorem four_steps_append_four_frames : (run 4 start).history.length = 4 := by
  rw [run_history_length]
  rfl

theorem every_run_step_is_strict (n : Nat) :
    run (n + 1) start ≠ run n start :=
  run_step_strict n start

theorem every_run_step_preserves_process_order (n : Nat) :
    ProcessLe (run n start) (run (n + 1) start) :=
  run_step_information n start

-- The carrier reaches total in four steps; later steps keep the carrier there
-- while winding and append-only history continue to advance.
theorem total_carrier_persists (n : Nat) :
    (run n ⟨total, ⟨.p00, 0⟩, []⟩).carrier = total :=
  run_from_total_carrier n []

#print axioms split_fuse_returns
#print axioms information_step
#print axioms reentry_order_matters
#print axioms total_is_reentry_fixed
#print axioms frame_split_reassembles
#print axioms step_preserves_process_order
#print axioms step_appends_current_frame
#print axioms step_changes_process_even_at_total
#print axioms four_steps_reach_total
#print axioms four_steps_complete_one_winding
#print axioms four_steps_append_four_frames
#print axioms every_run_step_is_strict
#print axioms every_run_step_preserves_process_order
#print axioms total_carrier_persists

end Imscribing.FiveLatticeConstructs.PrimaLogicaKernelIndependentTemplate

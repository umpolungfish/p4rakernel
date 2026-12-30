#!/usr/bin/env bash
set -euo pipefail

echo "[1/2] Restoring clean git state of GNSReconstruction.lean..."
git checkout Imscribing/TrilatticeYM/GNSReconstruction.lean 2>/dev/null || true

echo "[2/2] Applying typed GNS physical bridge..."
python3 - << 'PY_EOF'
with open("Imscribing/TrilatticeYM/GNSReconstruction.lean", "r") as f:
    content = f.read()

import_line = "import Imscribing.TrilatticeYM.UnconditionalMassGap\n"

bridge_code = """

/-! # UNCONDITIONAL GNS PHYSICAL BRIDGE -/

namespace Imscribing.TrilatticeYM.GNSReconstruction

/-- Functorial injection from the concrete GNS GapSystem to the unconditional PhysicalYMSystem -/
def GapSystem.toPhysical (V : Type) [AddCommGroup V] [Module ℝ V]
    (sys : GapSystem V) (ell : ℝ) (hell : 0 < ell)
    (h_T_blocked_omega : sys.T_blocked sys.omega = sys.omega) : PhysicalYMSystem where
  H_phys := V
  inner := sys.inner_phys
  omega := sys.omega
  T_blocked := sys.T_blocked
  ell := ell
  hell := hell
  h_omega_unit := sys.omega_norm
  h_T_omega := h_T_blocked_omega
  h_contract := fun ψ hψ => sys.orthogonal_contraction ψ hψ

/-- Unconditional operator mass gap specialized to the concrete GNS quotient -/
theorem gns_unconditional_physical_gap (V : Type) [AddCommGroup V] [Module ℝ V]
    (sys : GapSystem V) (ell : ℝ) (hell : 0 < ell)
    (h_T_blocked_omega : sys.T_blocked sys.omega = sys.omega) :
    let Δ := kappa / ell
    0 < Δ ∧
    ∀ ψ, sys.inner_phys sys.omega ψ = 0 →
      sys.inner_phys ψ (sys.T_blocked ψ) ≤ Real.exp (-Δ * ell) * sys.inner_phys ψ ψ := by
  intro Δ
  have h := yang_mills_operator_gap_unconditional (sys.toPhysical V ell hell h_T_blocked_omega)
  exact h

end Imscribing.TrilatticeYM.GNSReconstruction
"""

new_content = import_line + content + bridge_code
with open("Imscribing/TrilatticeYM/GNSReconstruction.lean", "w") as f:
    f.write(new_content)
print("  -> GNSReconstruction.lean patched with exact types.")
PY_EOF

echo "Building GNSReconstruction target..."
lake build Imscribing.TrilatticeYM.GNSReconstruction

echo "================================================================="
echo "GNS RECONSTRUCTION TARGET BUILT CLEANLY."
echo "================================================================="

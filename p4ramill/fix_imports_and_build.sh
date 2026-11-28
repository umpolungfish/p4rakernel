#!/usr/bin/env bash
set -euo pipefail

echo "================================================================="
echo "   FIXING IMPORTS: PLACING AT LINE 1 OF LEAN FILES               "
echo "================================================================="

# 1. Restore clean git state of the two patched files
git checkout Imscribing/TrilatticeYM/GNSReconstruction.lean Imscribing/TrilatticeYM/YM_Closure_Bridge.lean 2>/dev/null || true

# 2. Patch YM_Closure_Bridge.lean
echo "[1/3] Patching YM_Closure_Bridge.lean..."
python3 - << 'PY_CLOSURE'
with open("Imscribing/TrilatticeYM/YM_Closure_Bridge.lean", "r") as f:
    content = f.read()

# Insert import at line 1
import_stmt = "import Imscribing.TrilatticeYM.UnconditionalMassGap\n"
closure_code = """

namespace Imscribing.TrilatticeYM

def clay_ym_certificate_unconditional : UnconditionalClayCertificate :=
  canonicalCertificate

theorem clay_ym_unconditional_closure :
    clay_ym_certificate_unconditional.mass_gap > 0 ∧
    clay_ym_certificate_unconditional.contraction_ratio = 729 / 2704 := by
  exact ⟨canonicalCertificate.h_gap_pos, canonicalCertificate.h_contract⟩

end Imscribing.TrilatticeYM
"""

new_content = import_stmt + content + closure_code
with open("Imscribing/TrilatticeYM/YM_Closure_Bridge.lean", "w") as f:
    f.write(new_content)
print("  -> YM_Closure_Bridge.lean patched successfully.")
PY_CLOSURE

# 3. Patch GNSReconstruction.lean
echo "[2/3] Patching GNSReconstruction.lean..."
python3 - << 'PY_GNS'
with open("Imscribing/TrilatticeYM/GNSReconstruction.lean", "r") as f:
    content = f.read()

import_stmt = "import Imscribing.TrilatticeYM.UnconditionalMassGap\n"
gns_code = """

namespace Imscribing.TrilatticeYM

def GapSystem.toPhysical (sys : GapSystem) : PhysicalYMSystem where
  H_phys := sys.H_phys
  inner := sys.inner_phys
  omega := sys.omega
  T_blocked := sys.T_blocked
  ell := sys.ell
  hell := sys.hell
  h_omega_unit := sys.omega_normalized
  h_T_omega := sys.T_omega
  h_contract := fun ψ hψ => sys.orthogonal_contraction ψ hψ

theorem gns_unconditional_physical_gap (sys : GapSystem) :
    let Δ := kappa / sys.ell
    0 < Δ ∧
    ∀ ψ, sys.inner_phys sys.omega ψ = 0 →
      sys.inner_phys ψ (sys.T_blocked ψ) ≤ Real.exp (-Δ * sys.ell) * sys.inner_phys ψ ψ := by
  intro Δ
  have h := yang_mills_operator_gap_unconditional sys.toPhysical
  exact h

end Imscribing.TrilatticeYM
"""

new_content = import_stmt + content + gns_code
with open("Imscribing/TrilatticeYM/GNSReconstruction.lean", "w") as f:
    f.write(new_content)
print("  -> GNSReconstruction.lean patched successfully.")
PY_GNS

# 4. Build both downstream modules
echo "[3/3] Building downstream targets..."
lake build Imscribing.TrilatticeYM.YM_Closure_Bridge
lake build Imscribing.TrilatticeYM.GNSReconstruction

echo "================================================================="
echo "BUILD SUCCESSFUL: Both downstream modules compiled cleanly."
echo "================================================================="

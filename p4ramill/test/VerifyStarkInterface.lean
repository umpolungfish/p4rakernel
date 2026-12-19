import Imscribing.Millennium.Stark_Resolution

set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

open Imscribing.Millennium.StarkCharacterD2048
open Imscribing.Millennium.StarkRungOne
open Imscribing.Millennium.StarkRungFour
open Imscribing.Millennium.ClinkStarkBridge
open Imscribing.Millennium.StarkDualLimit

-- Exact interface of the Stark master closure at d = 2048, with the
-- discriminant conductor discharged from squarefreeness.

namespace Imscribing.Millennium.StarkClassNumberField

-- 1. Exact arithmetic constants
#check (finrank_F : Module.finrank ℚ F = 2)
#check (discr_radicand_squarefree : Squarefree (4190205 : ℕ))
#check (discr_radicand_mod_four : (4190205 : ℤ) % 4 = 1)

-- 2. Trace evaluations and the order discriminant
#check (trace_root_polyF : Algebra.trace ℚ F (AdjoinRoot.root polyF : F) = 0)
#check (trace_one_F : Algebra.trace ℚ F (1 : F) = 2)
#check (trace_omegaF : Algebra.trace ℚ F omegaF = 1)
#check (trace_omegaF_sq : Algebra.trace ℚ F (omegaF ^ 2) = 2095103)
#check (discr_basisOmegaVec : Algebra.discr ℚ basisOmegaVec = 4190205)

-- 3. Conductor reduction: O_F = Z[ω] from squarefreeness
#check (discr_relation :
  (4190205 : ℚ) = (((omegaInIntegralMatrixZ.det : ℤ) : ℚ) ^ 2) * (NumberField.discr F : ℚ))
#check (conductor_det_sq_eq_one : omegaInIntegralMatrixZ.det ^ 2 = (1 : ℤ))
#check (discr_F_eq_4190205 : NumberField.discr F = 4190205)
#check (stark_discr_receipt : |NumberField.discr F| = (4190205 : ℤ))

-- 4. The analytic inputs are explicit hypotheses, not axioms:
--    class number 64 and the Kronecker log-sum relation. The residue equality
--    is a theorem derived from them.
#check StarkAnalyticInputs
#check (classNumber_F : StarkAnalyticInputs → NumberField.classNumber F = 64)
#check (regulator_F :
  NumberField.Units.regulator F = Real.log ((2047 + Real.sqrt 4190205) / 2))
#check (residue_eq_L_one_re : StarkAnalyticInputs →
  NumberField.dedekindZeta_residue F = (ZMod.LFunction qchar 1).re)

-- 5. Class-number formula specialization
#check (cnf_of_class_number_formula : StarkAnalyticInputs →
  ((Real.sqrt (con : ℝ) : ℝ) : ℂ) * ZMod.LFunction qchar 1
    = (2 : ℂ) * ((((hField : ℕ) : ℝ) * Real.log (epsilonReal 2048) : ℝ) : ℂ))

end Imscribing.Millennium.StarkClassNumberField

namespace Imscribing.Millennium.StarkResolution

-- 6. Terminal master theorem
#check stark_master_closure

end Imscribing.Millennium.StarkResolution

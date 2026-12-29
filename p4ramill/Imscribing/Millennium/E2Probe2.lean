import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Summable
import Mathlib.Topology.Algebra.InfiniteSum.ConditionalInt
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal
import Mathlib.NumberTheory.ModularForms.DedekindEta
import Mathlib.NumberTheory.ModularForms.SlashActions
import Mathlib.NumberTheory.ModularForms.Identities
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

set_option linter.unusedVariables false

open UpperHalfPlane ModularForm ModularGroup Filter Complex Set SummationFilter Finset
open scoped Real Topology Nat

section Probes

#check @Summable.congr
#check @Finset.summable_compl_iff
#check @SlashAction.slash_mul
#check @SlashInvariantForm.slash_S_apply
#check @SlashInvariantForm.slash_mul
#check @logDeriv_mul
#check @MultipliableLocallyUniformlyOn.differentiableOn
#check @tsum_zero_pnat_eq_tsum_nat
#check @tsum_int_eq_zero_add_tsum_pnat
#check @summable_pnat_iff_summable_nat
#check @summable_int_iff_summable_nat_and_neg
#check @cot_series_rep
#check @pi_mul_cot_pi_q_exp
#check @cotTerm
#check @summable_cotTerm
#check @integerComplement
#check @im_pnat_div_pos
#check @coe_mem_integerComplement
#check @tendsto_inv_atTop_nhds_zero_nat
#check @PNat.tendsto_comp_val_iff
#check @Nat.map_cast_int_atTop
#check @HasSum.tsum_eq
#check @tsum_zero
#check @tsum_mul_left
#check @Summable.hasSum
#check @Summable.tendsto_zero_of_even_summable_symmetricIcc
#check @tsum_symmetricIcc_eq_tsum_symmetricIco
#check @Equiv.summable_iff
#check @Equiv.neg
#check @eventually_cofinite_ne
#check @tsum_congr
#check @HasSum.congr
#check @Tendsto.congr
#check @PNat.coe_injective
#check @DifferentiableOn.finsetProd
#check @pow_le_pow_left₀
#check @norm_exp_two_pi_I_lt_one
#check @summable_norm_pow_mul_geometric_div_one_sub
#check @tsum_pow_div_one_sub_eq_tsum_sigma
#check @riemannZeta_two
#check @linear_ne_zero
#check @hasSum_symmetricIco_int_iff
#check @hasSum_symmetricIcc_iff
#check @ModularForm.tsum_logDeriv_eta_q
#check @ModularForm.eta_q_eq_pow
#check @Complex.exp_nsmul
#check @Function.Periodic.qParam
#check @zpow_two
#check @inv_neg
#check @Filter.tendsto_natCast_atTop_atTop

end Probes

import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Summable
import Mathlib.Topology.Algebra.InfiniteSum.ConditionalInt
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.NumberTheory.ModularForms.DedekindEta
import Mathlib.NumberTheory.ModularForms.Identities
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

set_option linter.unusedVariables false

open UpperHalfPlane ModularForm ModularGroup Filter Complex Set SummationFilter Finset
open scoped Real Topology Nat

section Probes

#check @hasSum_symmetricIcc_iff
#check @hasSum_symmetricIco_int_iff
#check @Summable.tsum_add
#check @Summable.tsum_sub
#check @Summable.tsum_comm
#check @Summable.tsum_comm'
#check @Equiv.tsum_eq
#check @finTwoArrowEquiv
#check @SlashInvariantForm.slash_S_apply
#check @SlashAction.slash_one
#check @SlashAction.sub_slash
#check @UpperHalfPlane.coe_im_pos
#check @Periodic.qParam_ne_zero
#check @logDeriv_comp
#check @logDeriv_exp
#check @logDeriv_apply
#check @summable_nat_add_iff
#check @summable_geometric_of_lt_one
#check @Summable.congr_cofinite
#check @Filter.EventuallyEq.summable_iff
#check @HasDerivAt.const_mul
#check @Complex.hasDerivAt_exp
#check @mul_ne_zero_iff
#check @isOpen_upperHalfPlaneSet
#check @MultipliableLocallyUniformlyOn
#check @HasProdLocallyUniformlyOn
#check @Summable.prod
#check @Summable.tsum_prod
#check @Summable.tsum_sigma
#check @Summable.mul_left
#check @Complex.hasDerivAt_logDeriv
#check @UpperHalfPlane.coe_vadd
#check @UpperHalfPlane.denom_S
#check @SL_slash_def
#check @ModularGroup.denom_apply
#check @UpperHalfPlane.upperHalfPlaneSet
#check @EisensteinSeries.linear_left_summable
#check @EisensteinSeries.linear_right_summable
#check @EisensteinSeries.summable_linear_left_mul_linear_left
#check @EisensteinSeries.summable_linear_right_add_one_mul_linear_right
#check @EisensteinSeries.tendsto_zero_inv_linear
#check @EisensteinSeries.tendsto_zero_inv_linear_sub
#check @EisensteinSeries.isBigO_linear_add_const_vec
#check @EisensteinSeries.summable_of_isBigO_rpow_norm
#check @EisensteinSeries.G2_eq_tsum_cexp
#check @EisensteinSeries.G2_eq_tsum_symmetricIco
#check @EisensteinSeries.summable_e2Summand_symmetricIco
#check @EisensteinSeries.e2Summand_summable
#check @tsum_pnat_eq_tsum_succ
#check @tsum_int_eq_zero_add_two_mul_tsum_pnat
#check @tsum_pow_div_one_sub_eq_tsum_sigma
#check @summable_norm_pow_mul_geometric_div_one_sub
#check @norm_exp_two_pi_I_lt_one
#check @tendsto_zero_geometric_tsum_pnat
#check @Complex.exp_int_mul_two_pi_mul_I
#check @Function.Periodic.nat_mul
#check @Filter.Tendsto.nhdsTendsto

end Probes

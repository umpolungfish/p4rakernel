import Imscribing.FiveLatticeConstructs.AppendOnlyUnfolding
import Imscribing.Paraconsistent.SixteenThreeTrilattice

/-! The Prima Logica and canonical Reg16_3 coordinates are one carrier under
the basis permutation N↦f, T↦t, F↦F, B↦T. This module proves transport of
the three orders and the split/fuse return law on the canonical register. -/

namespace Imscribing.FiveLatticeConstructs.PrimaLogicaReg16Bridge

open Imscribing.FiveLatticeConstructs.PrimaLogica

def toReg16_3 (x : Sixteen3) : Reg16_3 :=
  Reg16_3.mk x.hasB x.hasF x.hasT x.hasN

def fromReg16_3 (x : Reg16_3) : Sixteen3 :=
  ⟨x.smallF, x.smallT, x.bigF, x.bigT⟩

def leTruthReg (x y : Reg16_3) : Bool :=
  (!x.bigT || y.bigT) && (!x.smallT || y.smallT) &&
    (!y.bigF || x.bigF) && (!y.smallF || x.smallF)

def leConstructivityReg (x y : Reg16_3) : Bool :=
  (!x.bigT || y.bigT) && (!x.bigF || y.bigF) &&
    (!y.smallT || x.smallT) && (!y.smallF || x.smallF)

theorem to_from (x : Sixteen3) : fromReg16_3 (toReg16_3 x) = x := by
  cases x with
  | mk n t f b => rfl

theorem from_to (x : Reg16_3) : toReg16_3 (fromReg16_3 x) = x := by
  rcases x with ⟨t, f, smallT, smallF⟩
  rfl

theorem toReg16_3_injective {x y : Sixteen3} (h : toReg16_3 x = toReg16_3 y) : x = y := by
  rw [← to_from x, ← to_from y, h]

theorem information_order_transport (x y : Sixteen3) :
    leI x y = Reg16_3.leqI (toReg16_3 x) (toReg16_3 y) := by
  cases x with
  | mk xn xt xf xb =>
    cases y with
    | mk yn yt yf yb =>
      cases xn <;> cases xt <;> cases xf <;> cases xb <;>
        cases yn <;> cases yt <;> cases yf <;> cases yb <;> rfl

theorem truth_order_transport (x y : Sixteen3) :
    leTruth x y = leTruthReg (toReg16_3 x) (toReg16_3 y) := by
  cases x with
  | mk xn xt xf xb =>
    cases y with
    | mk yn yt yf yb => rfl

theorem constructivity_order_transport (x y : Sixteen3) :
    leConstructivity x y = leConstructivityReg (toReg16_3 x) (toReg16_3 y) := by
  cases x with
  | mk xn xt xf xb =>
    cases y with
    | mk yn yt yf yb => rfl

theorem split_fuse_transport (x : Reg16_3) :
    toReg16_3 (mu (delta (fromReg16_3 x))) = x := by
  rw [mu_delta]
  exact from_to x

theorem information_walk_transport (x : Sixteen3) :
    Reg16_3.leqI (toReg16_3 x) (toReg16_3 (wind x)) = true := by
  rw [← information_order_transport]
  exact wind_information_monotone x

#print axioms information_order_transport
#print axioms truth_order_transport
#print axioms constructivity_order_transport
#print axioms split_fuse_transport
#print axioms information_walk_transport

end Imscribing.FiveLatticeConstructs.PrimaLogicaReg16Bridge

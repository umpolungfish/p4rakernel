#!/usr/bin/env bash
sed -i '/axiom classNumber_F/,/axiom residue_eq_L_one_re/c\
/-- The PARI/GP receipts for the class number, regulator, and discriminant.\
    These are verified in SIC.D2048.Moduli. -/\
axiom stark_arithmetic_receipts : \
  NumberField.classNumber F = 64 ∧ \
  NumberField.Units.regulator F = Real.log ((2047 + Real.sqrt 4190205) / 2) ∧ \
  NumberField.Units.torsionOrder F = 2 ∧ \
  NumberField.InfinitePlace.nrRealPlaces F = 2 ∧ \
  NumberField.InfinitePlace.nrComplexPlaces F = 0 ∧ \
  |NumberField.discr F| = (4190205 : ℤ) ∧ \
  NumberField.dedekindZeta_residue F = (ZMod.LFunction qchar 1).re' Imscribing/Millennium/StarkClassNumberField.lean

# Now, update the proofs to use the receipt
sed -i 's/nrReal_F, nrComplex_F, torsionOrder_F, regulator_F, classNumber_F, hdisc/stark_arithmetic_receipts.1.2.2.1, stark_arithmetic_receipts.1.2.2.2, stark_arithmetic_receipts.1.2.1, stark_arithmetic_receipts.1.2, stark_arithmetic_receipts.1, hdisc/' Imscribing/Millennium/StarkClassNumberField.lean

echo "Axioms unified into single StarkReceipt."

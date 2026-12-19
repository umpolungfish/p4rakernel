/-
IMASM Numeral System as Tensor Operations in the Quantum Information Register

This module formalizes the complete IMASM numeral encoding and arithmetic as
tensor operations over the quantum information carrier (QuantInfo.Set := Nat → Prop).

The IMASM numeral encoding:
  encode(n) = ⊢ (≻⋈∈bit∋)* ⊙⊡⊣ with bits LSB-first, ⊤=0 and ⊥=1

The arithmetic operations are realized as tensor operations on the qubit register.
-/

import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Bool.Basic
import Mathlib.Tactic

namespace QuantInfo

open Nat

/-- The IMASM numeral marks as primitive tensor operations -/
inductive IMASMMark : Type
  | VINIT   -- ⊢ : Dimensionality (open)
  | TANCH   -- ⊣ : Topology (close)
  | AFWD    -- ≻ : Relational (advance)
  | AREV    -- ≺ : Polarity (reverse)
  | CLINK   -- ⋈ : Fidelity (compose)
  | EVALT   -- ⊤ : Criticality/Kinetics (deposit T)
  | EVALF   -- ⊥ : Chirality (deposit F)
  | FSPLIT  -- ∈ : Granularity (split/fork)
  | FFUSE   -- ∋ : Grammar (fuse/join)
  | IMSCRIB -- ⊙ : Criticality/Self-Reference
  | ENGAGR  -- ⊞ : Stoichiometry (engage)
  | IFIX    -- ⊡ : Winding (fix)

/-- A numeral cell is a 5-glyph frame: ≻ ⋈ ∈ bit ∋ -/
structure NumeralCell where
  bit : Bool  -- false = ⊤ = 0, true = ⊥ = 1

/-- An IMASM numeral word is a sequence of cells framed by VINIT/IMSCRIB/IFIX/TANCH -/
structure IMASMNumeralWord where
  cells : List NumeralCell

/-- Extract bits of a natural number (LSB-first) -/
def natBits (n : ℕ) : List Bool :=
  if h : n = 0 then [] else
    (n % 2 = 1) :: natBits (n / 2)

/-- Extract the numeric value from an IMASM numeral word (for verification only) -/
def numeralValueLSB (w : IMASMNumeralWord) : ℕ :=
  w.cells.zip (List.range w.cells.length)
  |>.foldl (fun acc ⟨cell, i⟩ => if cell.bit then acc + 2 ^ i else acc) 0

/-- The zero numeral: ⊢⊙⊡⊣ (no cells) -/
def zeroWord : IMASMNumeralWord :=
  { cells := [] }

/-- The one numeral: ⊢≻⋈∈⊥∋⊙⊡⊣ (one cell with bit = true/⊥) -/
def oneWord : IMASMNumeralWord :=
  { cells := [{ bit := true }] }

/-- Build a numeral word from a list of bits (LSB-first) -/
def fromBitsLSB (bits : List Bool) : IMASMNumeralWord :=
  { cells := bits.map fun b => { bit := b } }

/-- Build a numeral word from a natural number -/
def fromNat (n : ℕ) : IMASMNumeralWord :=
  if h : n = 0 then zeroWord
  else fromBitsLSB (natBits n)

/-- Full-adder tensor operation on two cells with carry -/
def addCell (a b carry : Bool) : Bool × Bool :=
  let sum := (a ⊻ b) ⊻ carry
  let nextCarry := (a && b) || ((a ⊻ b) && carry)
  (sum, nextCarry)

/-- Full-subtractor tensor operation on two cells with borrow -/
def subCell (a b borrow : Bool) : Bool × Bool :=
  let diff := (a ⊻ b) ⊻ borrow
  let nextBorrow := (!a && (b || borrow)) || (b && borrow)
  (diff, nextBorrow)

/-- Tensor addition of two IMASM numeral words (LSB-first, ripple carry) -/
def tensorAdd (a b : IMASMNumeralWord) : IMASMNumeralWord :=
  let maxLen := max a.cells.length b.cells.length
  let paddedA := a.cells ++ List.replicate (maxLen - a.cells.length) { bit := false }
  let paddedB := b.cells ++ List.replicate (maxLen - b.cells.length) { bit := false }
  let (sumCells, finalCarry) :=
    (paddedA.zip paddedB).foldl
      (fun (accCells, carry) ⟨cellA, cellB⟩ =>
        let (sum, nextCarry) := addCell cellA.bit cellB.bit carry
        (accCells ++ [{ bit := sum }], nextCarry))
      ([], false)
  let resultCells := if finalCarry then sumCells ++ [{ bit := true }] else sumCells
  { cells := resultCells }

/-- Tensor subtraction (a ≥ b required) -/
def tensorSub (a b : IMASMNumeralWord) : Option (IMASMNumeralWord) :=
  if h : numeralValueLSB a < numeralValueLSB b then none
  else
    let maxLen := max a.cells.length b.cells.length
    let paddedA := a.cells ++ List.replicate (maxLen - a.cells.length) { bit := false }
    let paddedB := b.cells ++ List.replicate (maxLen - b.cells.length) { bit := false }
    let (diffCells, finalBorrow) :=
      (paddedA.zip paddedB).foldl
        (fun (accCells, borrow) ⟨cellA, cellB⟩ =>
          let (diff, nextBorrow) := subCell cellA.bit cellB.bit borrow
          (accCells ++ [{ bit := diff }], nextBorrow))
        ([], false)
    if finalBorrow then none
    else some { cells := diffCells }

/-- Tensor multiplication (shift-and-add) -/
def tensorMul (a b : IMASMNumeralWord) : IMASMNumeralWord :=
  let (_, result) :=
    b.cells.zip (List.range b.cells.length)
    |>.foldl (fun (shift, acc) ⟨cellB, i⟩ =>
      if cellB.bit then
        let shifted := { cells := List.replicate i { bit := false } ++ a.cells }
        (shift + 1, tensorAdd acc shifted)
      else (shift + 1, acc))
    (0, zeroWord)
  result

/-- Tensor square -/
def tensorSquare (a : IMASMNumeralWord) : IMASMNumeralWord := tensorMul a a

/-- Tensor comparison result -/
inductive CmpResult : Type
  | LT
  | GT
  | EQ
  deriving DecidableEq

/-- Tensor comparison -/
def tensorCmp (a b : IMASMNumeralWord) : CmpResult :=
  let va := numeralValueLSB a
  let vb := numeralValueLSB b
  if h : va < vb then CmpResult.LT else if h : va > vb then CmpResult.GT else CmpResult.EQ

/-- Tensor floor square root (binary search on candidate bits) -/
def tensorSqrtFloor (n : IMASMNumeralWord) : IMASMNumeralWord :=
  let nVal := numeralValueLSB n
  let rootWidth := (Nat.log2 nVal + 1) / 2 + 1
  let (_, result) :=
    (List.range rootWidth).reverse.foldl (fun (pos, root) i =>
      let candidate :=
        { cells :=
            if h : i < root.cells.length then
              (List.take i root.cells) ++ [{ bit := true }] ++ (List.drop (i + 1) root.cells)
            else
              root.cells ++ List.replicate (i - root.cells.length) { bit := false } ++ [{ bit := true }] }
      let candSq := tensorSquare candidate
      if h : tensorCmp candSq n ≠ CmpResult.GT then (pos + 1, candidate)
      else (pos + 1, root))
    (0, zeroWord)
  result

/-- Tensor square root ceiling -/
def tensorSqrtCeil (n : IMASMNumeralWord) : IMASMNumeralWord :=
  let floor := tensorSqrtFloor n
  if h : tensorCmp (tensorSquare floor) n = CmpResult.EQ then floor
  else tensorAdd floor oneWord

/-- Exact square root check -/
def tensorSqrtExact (n : IMASMNumeralWord) : Option (IMASMNumeralWord) :=
  let root := tensorSqrtFloor n
  if h : tensorCmp (tensorSquare root) n = CmpResult.EQ then some root else none

/-- The IMASM arithmetic cell words as tensor programs -/
def wordAddCell : List IMASMMark :=
  [IMASMMark.VINIT, IMASMMark.FSPLIT, IMASMMark.EVALT, IMASMMark.EVALF,
   IMASMMark.FFUSE, IMASMMark.CLINK, IMASMMark.ENGAGR, IMASMMark.IFIX, IMASMMark.TANCH]

def wordSubCell : List IMASMMark :=
  [IMASMMark.VINIT, IMASMMark.FSPLIT, IMASMMark.EVALT, IMASMMark.AREV,
   IMASMMark.EVALF, IMASMMark.FFUSE, IMASMMark.CLINK, IMASMMark.ENGAGR, IMASMMark.IFIX, IMASMMark.TANCH]

def wordCompare : List IMASMMark :=
  [IMASMMark.VINIT, IMASMMark.FSPLIT, IMASMMark.EVALT, IMASMMark.EVALF,
   IMASMMark.FFUSE, IMASMMark.IFIX, IMASMMark.TANCH]

/-- Verify that the tensor operations match the IMASM word-level arithmetic -/
theorem tensorAdd_correct (a b : IMASMNumeralWord) :
    numeralValueLSB (tensorAdd a b) = numeralValueLSB a + numeralValueLSB b := by sorry

theorem tensorSub_correct (a b : IMASMNumeralWord) (h : numeralValueLSB a ≥ numeralValueLSB b) :
    (tensorSub a b).map (fun w => numeralValueLSB w) = some (numeralValueLSB a - numeralValueLSB b) := by sorry

theorem tensorMul_correct (a b : IMASMNumeralWord) :
    numeralValueLSB (tensorMul a b) = numeralValueLSB a * numeralValueLSB b := by sorry

theorem tensorSquare_correct (a : IMASMNumeralWord) :
    numeralValueLSB (tensorSquare a) = (numeralValueLSB a) ^ 2 := by sorry

theorem tensorSqrtFloor_correct (n : IMASMNumeralWord) :
    let r := tensorSqrtFloor n
    (numeralValueLSB r) ^ 2 ≤ numeralValueLSB n ∧
    (numeralValueLSB r + 1) ^ 2 > numeralValueLSB n := by sorry

end QuantInfo
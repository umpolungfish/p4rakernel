import Init.Paraconsistent

/-!
  Imscribing/AbsoluteShtuka/P4raShtukaCarrier.lean
  Native p4rakernel Sixteen3 + checked reentry declarations for the 30-op shtuka.md trajectory.
  Axioms: strictly [propext, Classical.choice, Quot.sound].
-/

namespace Imscribing.AbsoluteShtuka.Carrier

open Lean

enable_trilattice

/-- Canonical Sixteen3 masks matching Lean.Sixteen3.ofMask (1, 2, 4, 8). -/
def maskVoid : Sixteen3 := Sixteen3.none
def maskN    : Sixteen3 := Sixteen3.ofMask 1
def maskT    : Sixteen3 := Sixteen3.ofMask 2
def maskF    : Sixteen3 := Sixteen3.ofMask 4
def maskGLUT : Sixteen3 := Sixteen3.ofMask 6   -- {T, F}: Ops 10, 19, 29 contradiction holds
def maskB    : Sixteen3 := Sixteen3.ofMask 8
def maskAll  : Sixteen3 := Sixteen3.all        -- [B] = {N, T, F, B}: Op 30 permanent ROM lock

/-- Monotone informational walk step advancing from Void to [B]. -/
def shtukaWalkStep (x : Sixteen3) : Sixteen3 :=
  if !x.hasN then Sixteen3.join_i x maskN
  else if !x.hasT then Sixteen3.join_i x maskT
  else if !x.hasF then Sixteen3.join_i x maskF
  else if !x.hasB then Sixteen3.join_i x maskB
  else x

/-- Checked kernel reentry fixed-point for paraconsistent GLUT holding (Ops 10, 19, 29). -/
reentry shtukaGlutHold (f : Sixteen3) : Sixteen3 :=
  Sixteen3.join_i f maskGLUT

/-- Checked kernel reentry fixed-point for total [B] ROM lock (Op 30). -/
reentry shtukaTotalLock (f : Sixteen3) : Sixteen3 :=
  Sixteen3.join_i f maskAll

theorem shtukaGlutHold_eq : shtukaGlutHold = maskGLUT := rfl
theorem shtukaGlutHold_paraconsistent :
    shtukaGlutHold.hasT = true ∧ shtukaGlutHold.hasF = true := ⟨rfl, rfl⟩
theorem shtukaTotalLock_eq : shtukaTotalLock = maskAll := rfl

/-- Lossless Frobenius polarity twist and split-fuse μ ∘ δ = id on native Lean.Sixteen3. -/
def frobTwist16 (x : Sixteen3) : Sixteen3 :=
  Sixteen3.ofBelnap x.hasN x.hasF x.hasT x.hasB

def delta16 (x : Sixteen3) : Sixteen3 × Sixteen3 :=
  (Sixteen3.ofBelnap false x.hasT false x.hasB,
   frobTwist16 (Sixteen3.ofBelnap x.hasN false x.hasF false))

def mu16 (p : Sixteen3 × Sixteen3) : Sixteen3 :=
  let a := p.1
  let b := frobTwist16 p.2
  Sixteen3.ofBelnap b.hasN a.hasT b.hasF a.hasB

theorem mu16_comp_delta16 (x : Sixteen3) : mu16 (delta16 x) = x := by
  cases x with
  | mk hN hT hF hB => rfl

end Imscribing.AbsoluteShtuka.Carrier

import Init

/-!
Executable reference semantics for SIXTEEN_3 Conway evolution.

A cell is the kernel's four-bit membership mask in bit order N,T,F,B.
The four membership rails evolve independently under B3/S23.
-/

namespace Lean.Sixteen3Life

/-- Whether the rail membership is present in a SIXTEEN_3 mask. -/
def railPresent (mask rail : Nat) : Bool :=
  ((mask / (2 ^ rail)) % 2) == 1

/-- Conway B3/S23 for one Boolean membership rail. -/
def conwayRail (alive : Bool) (neighbors : Nat) : Bool :=
  neighbors == 3 || (alive && neighbors == 2)

/-- Resolve one offset-coded neighbor coordinate.
    dx,dy = 0,1,2 represent offsets -1,0,+1. -/
def neighborPosition (x y dx dy width height : Nat) (toroidal : Bool) :
    Option (Nat × Nat) :=
  if toroidal then
    let nx := if dx == 0 then (x + width - 1) % width
              else if dx == 2 then (x + 1) % width else x
    let ny := if dy == 0 then (y + height - 1) % height
              else if dy == 2 then (y + 1) % height else y
    some (nx, ny)
  else if (dx == 0 && x == 0) || (dx == 2 && x + 1 >= width) ||
          (dy == 0 && y == 0) || (dy == 2 && y + 1 >= height) then
    none
  else
    let nx := if dx == 0 then x - 1 else if dx == 2 then x + 1 else x
    let ny := if dy == 0 then y - 1 else if dy == 2 then y + 1 else y
    some (nx, ny)

/-- Number of neighbors carrying one specific membership rail. -/
def railNeighborCount (board : List Nat) (width height x y rail : Nat)
    (toroidal : Bool) : Nat :=
  let positions := (List.range 3).flatMap fun dy =>
    (List.range 3).filterMap fun dx =>
      if dx == 1 && dy == 1 then none
      else
        match neighborPosition x y dx dy width height toroidal with
        | none => none
        | some (nx, ny) => some (ny * width + nx)
  positions.foldl (fun count index =>
    if railPresent (board.getD index 0) rail then count + 1 else count) 0

/-- Synchronous next mask at one cell. -/
def cellStep (board : List Nat) (width height x y : Nat)
    (toroidal : Bool) : Nat :=
  let current := board.getD (y * width + x) 0
  (List.range 4).foldl (fun result rail =>
    if conwayRail (railPresent current rail)
         (railNeighborCount board width height x y rail toroidal)
    then result + 2 ^ rail else result) 0

/-- One synchronous finite-grid generation. -/
def lifeStep (board : List Nat) (width height : Nat) (toroidal : Bool) :
    List Nat :=
  (List.range (width * height)).map fun index =>
    cellStep board width height (index % width) (index / width) toroidal

/-- Iterate the cellular automaton for n generations. -/
def run (board : List Nat) (width height : Nat) (toroidal : Bool) :
    Nat → List Nat
  | 0 => board
  | n + 1 => run (lifeStep board width height toroidal) width height toroidal n

/-- Ordinary horizontal T-only blinker. -/
def blinker : List Nat := [0, 0, 0, 2, 2, 2, 0, 0, 0]

/-- The first generation is vertical. -/
theorem blinker_turns_vertical :
    lifeStep blinker 3 3 false = [0, 2, 0, 0, 2, 0, 0, 2, 0] := by
  decide

/-- The ordinary blinker has period two under the SIXTEEN_3 lift. -/
theorem blinker_period_two :
    run blinker 3 3 false 2 = blinker := by
  decide

/-- Every rail uses the same B3/S23 rule, without cross-rail mixing. -/
theorem rail_rule_birth :
    conwayRail false 3 = true := by
  decide

theorem rail_rule_survival :
    conwayRail true 2 = true := by
  decide

theorem rail_rule_death :
    conwayRail true 1 = false := by
  decide

end Lean.Sixteen3Life

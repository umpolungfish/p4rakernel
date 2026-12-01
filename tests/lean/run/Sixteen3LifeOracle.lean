import Sixteen3Life

open Lean.Sixteen3Life

def renderMasks : List Nat → String
  | [] => ""
  | [value] => toString value
  | value :: rest => toString value ++ "," ++ renderMasks rest

def emitGeneration (generation : Nat) (board : List Nat) : IO Unit :=
  IO.println ("life " ++ toString generation ++ " " ++ renderMasks board)

def main : IO Unit := do
  let mut board := blinker
  emitGeneration 0 board
  for generation in List.range 4 do
    board := lifeStep board 3 3 false
    emitGeneration (generation + 1) board

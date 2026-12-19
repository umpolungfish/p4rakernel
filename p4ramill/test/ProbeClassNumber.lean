import Imscribing.Millennium.StarkClassNumberField

set_option maxHeartbeats 8000000

open Imscribing.Millennium.StarkClassNumberField

example : NumberField.classNumber F = 64 := by
  native_decide

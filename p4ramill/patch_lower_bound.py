#!/usr/bin/env python3
import pathlib
import sys


def replace_exact(src: str, old: str, new: str, label: str) -> str:
    count = src.count(old)
    if count != 1:
        raise RuntimeError(
            f"Expected exactly 1 match for block '{label}', found {count}."
        )
    return src.replace(old, new, 1)


OLD_SLICE_BLOCK = r"""private lemma drop_8_drop (k : ℕ) (l : List (ℕ × ℕ × ℤ)) :
    (l.drop k).drop 8 = l.drop (k + 8) := by
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    cases l with
    | nil => simp
    | cons x xs => simpa [Nat.succ_add] using ih xs

private lemma eds_slice_merge (k : ℕ) (l : List (ℕ × ℕ × ℤ)) :
    (l.drop k).take 8 ++ l.drop (k + 8) = l.drop k := by
  rw [← drop_8_drop k l, List.take_append_drop]

private lemma edsAllPairs_of_slices (l : List (ℕ × ℕ × ℤ))
    (h0 : edsAllPairs (l.take 8) = true)
    (h1 : edsAllPairs ((l.drop 8).take 8) = true)
    (h2 : edsAllPairs ((l.drop 16).take 8) = true)
    (h3 : edsAllPairs ((l.drop 24).take 8) = true)
    (h4 : edsAllPairs ((l.drop 32).take 8) = true)
    (h5 : edsAllPairs ((l.drop 40).take 8) = true)
    (h6 : edsAllPairs ((l.drop 48).take 8) = true)
    (h7 : edsAllPairs (l.drop 56) = true) :
    edsAllPairs l = true := by
  have hs : l.take 8 ++ ((l.drop 8).take 8 ++ ((l.drop 16).take 8 ++
      ((l.drop 24).take 8 ++ ((l.drop 32).take 8 ++ ((l.drop 40).take 8 ++
      ((l.drop 48).take 8 ++ l.drop 56)))))) = l := by
    rw [eds_slice_merge 48 l, eds_slice_merge 40 l, eds_slice_merge 32 l,
        eds_slice_merge 24 l, eds_slice_merge 16 l, eds_slice_merge 8 l,
        List.take_append_drop]
  rw [← hs]
  simp only [edsAllPairs_append, h0, h1, h2, h3, h4, h5, h6, h7, Bool.and_self]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 200000000 in
private theorem eds_ok_cert : eds.all edsOk = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 200000000 in
private theorem masterChunk0 : edsAllPairs (eds.take 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 200000000 in
private theorem masterChunk1 : edsAllPairs ((eds.drop 8).take 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 200000000 in
private theorem masterChunk2 : edsAllPairs ((eds.drop 16).take 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 200000000 in
private theorem masterChunk3 : edsAllPairs ((eds.drop 24).take 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 200000000 in
private theorem masterChunk4 : edsAllPairs ((eds.drop 32).take 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 200000000 in
private theorem masterChunk5 : edsAllPairs ((eds.drop 40).take 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 200000000 in
private theorem masterChunk6 : edsAllPairs ((eds.drop 48).take 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 200000000 in
private theorem masterChunk7 : edsAllPairs (eds.drop 56) = true := by
  decide +kernel

/-- The master kernel fact: across all pairs of cycle representatives,
    a bounded generator exists only inside a single cycle. -/
theorem masterFast : (eds.all edsOk && edsAllPairs eds) = true := by
  rw [eds_ok_cert, edsAllPairs_of_slices eds masterChunk0 masterChunk1 masterChunk2 masterChunk3
    masterChunk4 masterChunk5 masterChunk6 masterChunk7, Bool.and_self]"""

NEW_SLICE_BLOCK = r"""private lemma edsAllPairs_of_slices (l : List (ℕ × ℕ × ℤ))
    (h0 : edsAllPairs (l.take 8) = true)
    (h1 : edsAllPairs ((l.drop 8).take 8) = true)
    (h2 : edsAllPairs (((l.drop 8).drop 8).take 8) = true)
    (h3 : edsAllPairs ((((l.drop 8).drop 8).drop 8).take 8) = true)
    (h4 : edsAllPairs (((((l.drop 8).drop 8).drop 8).drop 8).take 8) = true)
    (h5 : edsAllPairs ((((((l.drop 8).drop 8).drop 8).drop 8).drop 8).take 8) = true)
    (h6 : edsAllPairs (((((((l.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).take 8) = true)
    (h7 : edsAllPairs (((((((l.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) = true) :
    edsAllPairs l = true := by
  have hs : l.take 8 ++ ((l.drop 8).take 8 ++ (((l.drop 8).drop 8).take 8 ++
      ((((l.drop 8).drop 8).drop 8).take 8 ++ (((((l.drop 8).drop 8).drop 8).drop 8).take 8 ++
      ((((((l.drop 8).drop 8).drop 8).drop 8).drop 8).take 8 ++
      (((((((l.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).take 8 ++
      (((((((l.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8))))))) = l := by
    rw [List.take_append_drop, List.take_append_drop, List.take_append_drop,
        List.take_append_drop, List.take_append_drop, List.take_append_drop,
        List.take_append_drop]
  rw [← hs]
  rw [edsAllPairs_append, h0, edsAllPairs_append, h1, edsAllPairs_append, h2,
      edsAllPairs_append, h3, edsAllPairs_append, h4, edsAllPairs_append, h5,
      edsAllPairs_append, h6, h7]
  rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 200000000 in
private theorem eds_ok_cert : eds.all edsOk = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 200000000 in
private theorem masterChunk0 : edsAllPairs (eds.take 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 200000000 in
private theorem masterChunk1 : edsAllPairs ((eds.drop 8).take 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 200000000 in
private theorem masterChunk2 : edsAllPairs (((eds.drop 8).drop 8).take 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 200000000 in
private theorem masterChunk3 : edsAllPairs ((((eds.drop 8).drop 8).drop 8).take 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 200000000 in
private theorem masterChunk4 : edsAllPairs (((((eds.drop 8).drop 8).drop 8).drop 8).take 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 200000000 in
private theorem masterChunk5 : edsAllPairs ((((((eds.drop 8).drop 8).drop 8).drop 8).drop 8).take 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 200000000 in
private theorem masterChunk6 : edsAllPairs (((((((eds.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).take 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 200000000 in
private theorem masterChunk7 : edsAllPairs (((((((eds.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) = true := by
  decide +kernel

/-- The master kernel fact: across all pairs of cycle representatives,
    a bounded generator exists only inside a single cycle. -/
theorem masterFast : (eds.all edsOk && edsAllPairs eds) = true := by
  rw [eds_ok_cert, edsAllPairs_of_slices eds masterChunk0 masterChunk1 masterChunk2 masterChunk3
    masterChunk4 masterChunk5 masterChunk6 masterChunk7]
  rfl"""


def main() -> None:
    if len(sys.argv) != 2:
        sys.exit("Usage: python3 patch_lower_bound_v3.py <path/to/StarkClassNumberLowerBound.lean>")

    path = pathlib.Path(sys.argv[1])
    src = path.read_text(encoding="utf-8")
    eol = "\r\n" if "\r\n" in src else "\n"
    norm = src.replace("\r\n", "\n")

    patched = replace_exact(norm, OLD_SLICE_BLOCK, NEW_SLICE_BLOCK, "drop_8_drop removal")
    path.write_text(patched.replace("\n", eol), encoding="utf-8")
    print(f"Patched {path}.")


if __name__ == "__main__":
    main()
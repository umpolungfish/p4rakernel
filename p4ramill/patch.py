from pathlib import Path

candidates = [
    Path("/home/mrnob0dy666/imsgct/p4rakernel/p4ramill/Imscribing/LefschetzWeilBridge.lean"),
    Path("Imscribing/LefschetzWeilBridge.lean"),
]
path = next((p for p in candidates if p.exists()), None)
if path is None:
    raise FileNotFoundError("Could not locate Imscribing/LefschetzWeilBridge.lean")

src = path.read_text(encoding="utf-8")

replacements = [
    (
        """private theorem vp_pow_ne {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : q ≠ p)
    (k : Nat) : vp q (p ^ k) = 0 := by
  induction k with
  | zero =>
    change vp q 1 = 0
    exact vp_one hq.1
  | succ m ih =>
    have hppos : 0 < p := by have := hp.1; omega
    have hpmpos : 0 < p ^ m := by
      induction m with
      | zero => simp
      | succ r ihr => rw [Nat.pow_succ]; exact Nat.mul_pos ihr hppos
    rw [Nat.pow_succ, vp_mul hq hpmpos hppos, ih, vp_prime_ne hq hp hne]""",
        """private theorem pow_pos_local (p e : Nat) (hp : 0 < p) : 0 < p ^ e := by
  induction e with
  | zero => simp
  | succ k ih => rw [Nat.pow_succ]; exact Nat.mul_pos ih hp

private theorem vp_pow_ne {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : q ≠ p)
    (k : Nat) : vp q (p ^ k) = 0 := by
  induction k with
  | zero =>
    change vp q 1 = 0
    exact vp_one hq.1
  | succ m ih =>
    have hppos : 0 < p := by have := hp.1; omega
    have hpmpos : 0 < p ^ m := pow_pos_local p m hppos
    rw [Nat.pow_succ, vp_mul hq hpmpos hppos, ih, vp_prime_ne hq hp hne]""",
    ),
    (
        """theorem weilSquareSum_nonneg (amp : ZetaZero → Int) (zeros : List ZetaZero) :
    0 ≤ weilSquareSum amp zeros := by
  induction zeros with
  | nil => decide""",
        """theorem weilSquareSum_nonneg (amp : ZetaZero → Int) (zeros : List ZetaZero) :
    0 ≤ weilSquareSum amp zeros := by
  induction zeros with
  | nil => dsimp [weilSquareSum]; omega""",
    ),
]

for idx, (old, new) in enumerate(replacements, 1):
    count = src.count(old)
    if count != 1:
        raise ValueError(f"Patch #{idx} matched {count} times (expected 1)")
    src = src.replace(old, new, 1)

path.write_text(src, encoding="utf-8")
print(f"Patched {len(replacements)} blocks in {path}")
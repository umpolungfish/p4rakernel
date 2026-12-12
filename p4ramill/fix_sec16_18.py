from pathlib import Path

p = Path("Imscribing/AbsoluteShtukaTower.lean")
s = p.read_text(encoding="utf-8")

# 1. Int.ofNat_mul -> Nat.cast_mul
assert s.count("Int.ofNat_mul") == 3
s = s.replace("Int.ofNat_mul", "Nat.cast_mul")

# 2. Drop redundant `; ring` after `norm_num` in chirpSum_four h2
old_h2 = """  have h2 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((2 : ℂ) ^ 2 / (4 : ℂ))) = 1 := by
    have ha : 2 * (Real.pi : ℂ) * Complex.I * ((2 : ℂ) ^ 2 / (4 : ℂ)) =
        2 * (Real.pi : ℂ) * Complex.I := by norm_num; ring"""
new_h2 = """  have h2 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((2 : ℂ) ^ 2 / (4 : ℂ))) = 1 := by
    have ha : 2 * (Real.pi : ℂ) * Complex.I * ((2 : ℂ) ^ 2 / (4 : ℂ)) =
        2 * (Real.pi : ℂ) * Complex.I := by norm_num"""
assert s.count(old_h2) == 1
s = s.replace(old_h2, new_h2, 1)

# 3. crt4Equiv.left_inv
old_crt_l = """        have h_add : u * d + 4 * v = 1 * (4 * d) + (u * d + 4 * v - 4 * d) := by
          rw [one_mul, Nat.add_comm, Nat.sub_add_cancel (Nat.le_of_not_lt hlt)]
        have hx : (u * d + 4 * v) % (4 * d) = u * d + 4 * v - 4 * d := by
          rw [h_add, mul_add_mod_eq (by omega)]"""
new_crt_l = """        have h_add : u * d + 4 * v = 1 * (4 * d) + (u * d + 4 * v - 4 * d) := by
          calc u * d + 4 * v
              = (u * d + 4 * v - 4 * d) + 4 * d :=
                  (Nat.sub_add_cancel (Nat.le_of_not_lt hlt)).symm
            _ = 1 * (4 * d) + (u * d + 4 * v - 4 * d) := by rw [one_mul, Nat.add_comm]
        have hlt2 : u * d + 4 * v - 4 * d < 4 * d := by nlinarith
        have hx : (u * d + 4 * v) % (4 * d) = u * d + 4 * v - 4 * d := by
          calc (u * d + 4 * v) % (4 * d)
              = (1 * (4 * d) + (u * d + 4 * v - 4 * d)) % (4 * d) :=
                  congrArg (· % (4 * d)) h_add
            _ = u * d + 4 * v - 4 * d := mul_add_mod_eq hlt2"""
assert s.count(old_crt_l) == 1
s = s.replace(old_crt_l, new_crt_l, 1)

# 4. crt4Equiv.right_inv drop redundant Nat.mod_mod
old_crt_r = "have hu' : u = x % 4 := by dsimp only [u]; rw [hd4, one_mul, Nat.mod_mod]"
new_crt_r = "have hu' : u = x % 4 := by dsimp only [u]; rw [hd4, one_mul]"
assert s.count(old_crt_r) == 1
s = s.replace(old_crt_r, new_crt_r, 1)

# 5. mul2Equiv.left_inv
old_mul2_l = """      have h_add : 2 * v = 1 * d + (2 * v - d) := by
        rw [one_mul, Nat.add_comm, Nat.sub_add_cancel (Nat.le_of_not_lt hlt)]
      have hx : (2 * v) % d = 2 * v - d := by
        rw [h_add, mul_add_mod_eq (by omega)]"""
new_mul2_l = """      have h_add : 2 * v = 1 * d + (2 * v - d) := by
        calc 2 * v
            = (2 * v - d) + d := (Nat.sub_add_cancel (Nat.le_of_not_lt hlt)).symm
          _ = 1 * d + (2 * v - d) := by rw [one_mul, Nat.add_comm]
      have hx : (2 * v) % d = 2 * v - d := by
        calc (2 * v) % d
            = (1 * d + (2 * v - d)) % d := congrArg (· % d) h_add
          _ = 2 * v - d := mul_add_mod_eq (by omega)"""
assert s.count(old_mul2_l) == 1
s = s.replace(old_mul2_l, new_mul2_l, 1)

p.write_text(s, encoding="utf-8")
print("Applied all 5 fixes cleanly.")

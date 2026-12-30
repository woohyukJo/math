import Classification.Core

/-! Digit arithmetic at arbitrary radix. The identities use the digit sum
in the classification statement, including at zero. -/
namespace Classification.General

variable {b : Nat}

theorem pow_grows (hb : 2 ≤ b) (k : Nat) : k < b^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := Nat.mul_le_mul_left (b^k) hb
    rw [Nat.pow_succ]
    omega

theorem digits_digit (hb : 2 ≤ b) (a x : Nat) (hx : x < b) :
    digits b (b*a+x) = digits b a + x := by
  have pos : 0 < b := by omega
  rw [digits_eq hb, Nat.mul_add_div pos, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hx, Nat.div_eq_of_lt hx, Nat.add_zero]

theorem digits_small (hb : 2 ≤ b) (x : Nat) (hx : x < b) : digits b x = x := by
  simpa [digits_zero] using digits_digit hb 0 x hx

theorem digits_prefix (hb : 2 ≤ b) (a k x : Nat) (hx : x < b^k) :
    digits b (a*b^k+x) = digits b a + digits b x := by
  have pos : 0 < b := by omega
  induction k generalizing x with
  | zero =>
    rw [Nat.pow_zero] at hx
    simp [show x = 0 by omega, digits_zero]
  | succ k ih =>
    rw [Nat.pow_succ] at hx
    have split : a*b^(k+1)+x = b*(a*b^k+x/b)+x%b := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_add, Nat.mul_comm b (a*b^k),
        Nat.add_assoc, Nat.div_add_mod]
    rw [split, digits_digit hb _ _ (Nat.mod_lt _ pos),
        ih _ ((Nat.div_lt_iff_lt_mul pos).mpr hx), digits_eq hb x, Nat.add_assoc]

theorem digits_shift (hb : 2 ≤ b) (a k : Nat) : digits b (a*b^k) = digits b a := by
  simpa [digits_zero] using digits_prefix hb a k 0 (Nat.pow_pos (by omega))

theorem digits_complement (hb : 2 ≤ b) (k x : Nat) (hx : x < b^k) :
    digits b (b^k-1-x) + digits b x = (b-1)*k := by
  have pos : 0 < b := by omega
  induction k generalizing x with
  | zero =>
    rw [Nat.pow_zero] at hx
    simp [show x = 0 by omega, digits_zero]
  | succ k ih =>
    rw [Nat.pow_succ] at hx ⊢
    have lt := (Nat.div_lt_iff_lt_mul pos).mpr hx
    have hm := Nat.mod_lt x pos
    have hd := Nat.div_add_mod x b
    have hl := Nat.mul_le_mul_left b lt
    rw [Nat.mul_succ] at hl
    have split : b^k*b-1-x = b*(b^k-1-x/b)+(b-1-x%b) := by
      rw [Nat.mul_comm (b^k) b, Nat.mul_sub, Nat.mul_sub, Nat.mul_one]
      omega
    rw [split, digits_digit hb _ _ (by omega), digits_eq hb x, Nat.mul_succ]
    have := ih _ lt
    omega

end Classification.General

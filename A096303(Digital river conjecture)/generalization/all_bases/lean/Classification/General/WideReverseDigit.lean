import Classification.General.WideReverseMass

/-! Bounds for complete leading-digit intervals. The average over
any initial string of digits is at least the full average. For the
first four digits a one-step Bernoulli bound is sharper. -/
namespace Classification.General.WideReverse
open Mass OrderedCharge

variable {b k h i j : Nat}

theorem digit_order (hb : 2 ≤ b) (small : i ≤ j) (high : j < b) :
    digit (weight b) b j ≤ digit (weight b) b i :=
  scaled_antitone (valid hb) small (by omega)

theorem before_upper (hb : 2 ≤ b) (short : h ≤ b) : W b h ≤ h*T b := by
  rw [W,← sumLevels_digit (valid hb) short,← sumLevels_const]
  apply sumLevels_le
  intro j hj
  have le := digit_order hb (Nat.zero_le j) (by omega)
  simpa only [digit,scaled,Nat.sub_zero,Nat.pow_zero,Nat.one_mul] using le

private theorem average (hb : 2 ≤ b) (short : h ≤ k) (bound : k ≤ b) :
    h*W b k ≤ k*W b h := by
  induction k with
  | zero => rw [show h=0 by omega];exact Nat.le_refl _
  | succ k ih =>
    by_cases eq : h=k+1
    · rw [eq];exact Nat.le_refl _
    have initial := ih (by omega) (by omega)
    have top : h*digit (weight b) b k ≤ W b h := by
      rw [W,← sumLevels_digit (valid hb) (by omega : h ≤ b),← sumLevels_const]
      exact sumLevels_le (fun j hj => digit_order hb (by omega) bound)
    have step : W b (k+1) = W b k + digit (weight b) b k := before_succ (valid hb) bound
    rw [step,Nat.mul_add,Nat.succ_mul]
    exact Nat.add_le_add initial top

theorem before_lower (hb : 11 ≤ b) (short : h ≤ b) : h*T b ≤ 2*W b h := by
  have le : h*G b ≤ b*W b h := by
    have test := average (by omega) short (Nat.le_refl _)
    unfold W at test
    rw [before_all] at test
    exact test
  have mean : b*T b ≤ 2*G b := by
    have := heavy hb
    unfold G T
    omega
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < b)
  calc
    _ = h*(b*T b) := Nat.mul_left_comm _ _ _
    _ ≤ h*(2*G b) := Nat.mul_le_mul_left _ mean
    _ = 2*(h*G b) := Nat.mul_left_comm _ _ _
    _ ≤ 2*(b*W b h) := Nat.mul_le_mul_left _ le
    _ = _ := Nat.mul_left_comm _ _ _

theorem four (hb : 128 ≤ b) : 7*T b ≤ 2*W b 4 := by
  have base : 2 ≤ b := by omega
  have pos : 0 < b := by omega
  have low : 7*b^3 ≤ 8*(b-1)^3 := by
    apply Nat.le_of_mul_le_mul_left _ pos
    calc
      _ = (7*b)*b^3 := by ac_rfl
      _ ≤ (8*(b-3))*b^3 := Nat.mul_le_mul_right _ (by omega)
      _ = 8*((b-3)*b^3) := Nat.mul_assoc _ _ _
      _ ≤ 8*(b*(b-1)^3) := Nat.mul_le_mul_left _ (bernoulli base 3)
      _ = _ := by ac_rfl
  have good : 7*T b ≤ 8*digit (weight b) b 3 := by
    change 7*b^(b-1) ≤ 8*((b-1)^3*b^(b-1-3))
    have h := Nat.mul_le_mul_left (b^(b-1-3)) low
    rw [Nat.mul_left_comm _ 7,Nat.pow_sub_mul_pow b (by omega : 3 ≤ b-1),
      Nat.mul_left_comm _ 8,Nat.mul_comm (b^(b-1-3))] at h
    exact h
  have top : 4*digit (weight b) b 3 ≤ W b 4 := by
    rw [W,← sumLevels_digit (valid base) (by omega : 4 ≤ b),← sumLevels_const]
    exact sumLevels_le (fun j hj => digit_order base (by omega) (by omega))
  omega

end Classification.General.WideReverse

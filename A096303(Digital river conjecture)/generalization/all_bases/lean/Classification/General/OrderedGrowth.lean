import Classification.General.CoefficientGrowth

/-! Uniform rational bound (b/(b−1))^b ≥ 163/60. The truncated
    polynomial is k! q^k times the first k+1 terms in the exponential
    series at m/q. Only its integer recurrence is used. -/

namespace Classification.General.OrderedCharge
open Mass

private def poly (q m : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => (k+1)*q*poly q m k + m^(k+1)

private theorem power_step (m k : Nat) :
    (m+1)^(k+1) ≤ m^(k+1) + (k+1)*(m+1)^k := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos m)
  rw [Nat.add_mul, Nat.mul_assoc (k+1), ← Nat.pow_succ]
  exact power_difference rfl _

private theorem poly_step (q m k : Nat) :
    q*poly q (m+1) k + (m+1)^k ≤ q*poly q m k + poly q (m+1) k := by
  induction k with
  | zero => simp [poly]
  | succ k ih =>
    rw [poly, poly]
    apply Nat.le_trans _ (Nat.le_of_eq (Nat.add_assoc _ _ _))
    apply Nat.add_le_add_right
    calc
      _ ≤ q*((k+1)*q*poly q (m+1) k + (m^(k+1)+(k+1)*(m+1)^k)) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left (power_step m k) _)
      _ = (k+1)*q * (q*poly q (m+1) k + (m+1)^k) + q*m^(k+1) := by
        simp only [Nat.mul_add]
        ac_rfl
      _ ≤ (k+1)*q * (q*poly q m k + poly q (m+1) k) + q*m^(k+1) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ ih) _
      _ = _ := by simp only [Nat.mul_add]; ac_rfl

private theorem poly_power (q k m : Nat) :
    poly q m k * (q-1)^m ≤ poly q 0 k * q^m := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    have step : (q-1)*poly q (m+1) k ≤ q*poly q m k := by
      rw [Nat.sub_mul, Nat.one_mul]
      exact Nat.sub_le_iff_le_add.mpr (Nat.le_trans (Nat.le_add_right _ _) (poly_step q m k))
    rw [Nat.pow_succ (q-1), Nat.pow_succ q]
    calc
      _ = ((q-1)*poly q (m+1) k)*(q-1)^m := by ac_rfl
      _ ≤ (q*poly q m k)*(q-1)^m := Nat.mul_le_mul_right _ step
      _ = q*(poly q m k * (q-1)^m) := Nat.mul_assoc _ _ _
      _ ≤ q*(poly q 0 k*q^m) := Nat.mul_le_mul_left _ ih
      _ = _ := by ac_rfl

private theorem poly_scale (q m k : Nat) : poly q (m*q) k = poly 1 m k*q^k := by
  induction k with
  | zero => simp [poly]
  | succ k ih =>
    rw [poly, poly, ih, Nat.mul_pow, Nat.mul_one, Nat.add_mul ((k+1)*_), Nat.pow_succ q]
    ac_rfl

theorem exponential_lower {b : Nat} (hb : 0 < b) :
    163*(b-1)^b ≤ 60*b^b := by
  have h := poly_power b 5 b
  have full := poly_scale b 1 5
  have zero := poly_scale b 0 5
  rw [Nat.one_mul] at full
  rw [Nat.zero_mul] at zero
  rw [full, zero, Nat.mul_right_comm, Nat.mul_right_comm (poly 1 0 5)] at h
  have result : 326*(b-1)^b ≤ 120*b^b := Nat.le_of_mul_le_mul_right h (Nat.pow_pos hb)
  omega

end Classification.General.OrderedCharge

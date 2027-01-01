import Classification.General.OrderedGrowth

/-! A rational sufficient bound for the exponent of a geometric weight. -/
namespace Classification.General.Radix.Crossing

variable {k t p : Nat}

theorem power_gap (hk : 2≤k) (size : k*60^t≤163^t) (le : k*t≤p) :
    k*(k-1)^p≤k^p := by
  have low := Nat.pow_le_pow_left (OrderedCharge.exponential_lower (by omega : 0<k)) t
  rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul] at low
  have pay : k*(k-1)^(k*t)≤k^(k*t) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<60) (n:=t))
    rw [← Nat.mul_assoc,Nat.mul_comm _ k]
    exact Nat.le_trans (Nat.mul_le_mul_right _ size) low
  obtain ⟨j,eq⟩ := Nat.exists_eq_add_of_le le
  rw [eq,Nat.pow_add,Nat.pow_add,← Nat.mul_assoc]
  exact Nat.mul_le_mul pay (Nat.pow_le_pow_left (Nat.sub_le k 1) _)

end Classification.General.Radix.Crossing

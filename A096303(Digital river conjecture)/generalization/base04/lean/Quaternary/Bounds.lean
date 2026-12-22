import Quaternary.Signed

namespace Quaternary

theorem linear (m : Nat) (hm : 6 ≤ m) : 16*m+10 < 4^m := by
  induction hm with
  | refl => decide
  | step _ ih => rw [Nat.pow_succ]; omega

/-- A deliberately loose bound for the short final clock. -/
def radius (k i : Nat) := 4^(k/2) + i * (8*k)

theorem radius_lt {k i : Nat} (hk : 12 ≤ k) (hi : i ≤ 4^(k/2)) :
    radius k i < 4^k := by
  have h := linear (k-k/2) (by omega)
  have lo : 8*k+1 < 4^(k-k/2) := by omega
  have hmul := Nat.mul_lt_mul_of_pos_left lo (Nat.pow_pos (by decide : 0 < 4) (n := k/2))
  rw [← Nat.pow_add, Nat.add_sub_of_le (by omega : k/2 ≤ k), Nat.mul_add, Nat.mul_one] at hmul
  have := Nat.mul_le_mul_right (8*k) hi
  unfold radius
  omega

theorem advance {K e k i n : Nat} {z : Int} (hk : 12 ≤ k) (hK : K ≤ 3*k) (he : e ≤ 1)
    (hn : i+n+1 ≤ 4^(k/2)) (hl : -(radius k i : Int) ≤ z) (hu : z ≤ radius k i) :
    -(radius k (i+1) : Int) ≤ update K e n z ∧ update K e n z ≤ radius k (i+1) := by
  have h := radius_lt (i := i) hk (by omega)
  have hp : 4^(k/2) ≤ radius k i := Nat.le_add_right _ _
  have b := s_le_of_lt_pow k z.toNat (by omega)
  have c := s_le_of_lt_pow k (-1-z).toNat (by omega)
  have d := s_le_of_lt_pow k n (by omega)
  have f := s_le_of_lt_pow k (n+e) (by omega)
  have eq : radius k (i+1) = radius k i + 8*k := by
    unfold radius
    rw [Nat.succ_mul, Nat.add_assoc]
  rw [eq]
  unfold update
  split <;> omega

theorem beginRun {K k : Nat} {z : Int} (hK : K ≤ 3*k) (hz : Within K z) :
    U K ≤ 4^(k/2) ∧ -(radius k 0 : Int) ≤ z ∧ z ≤ radius k 0 := by
  have h : W K ≤ 4^(k/2) := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨Nat.pow_le_pow_right (by decide) (by omega), ?_⟩
  simp only [radius, Nat.zero_mul, Nat.add_zero]
  unfold Within at hz
  omega

end Quaternary

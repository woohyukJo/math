import Classification.General.CoefficientGrowth

/-!
An explicit rational price for lines of speed b^v, v ≥ 2.
The first-order loss in the digit total is at most b(b−1)/(2 b^v).
-/
namespace Classification.General.Mass

def fastWeight (b v : Nat) : Weight := ⟨b^v-1, b^v⟩

variable {b v : Nat} {z : Weight}

theorem fast_square (hb : 11 ≤ b) (hv : 2 ≤ v) : b*b ≤ (fastWeight b v).q := by
  rw [← Nat.pow_two]
  exact Nat.pow_le_pow_right (by omega) hv

theorem fast_valid (hb : 11 ≤ b) (hv : 2 ≤ v) : (fastWeight b v).Valid := by
  have big := Nat.le_trans (Nat.mul_le_mul hb hb) (fast_square hb hv)
  change 11*11 ≤ b^v at big
  change 0 < b^v-1 ∧ b^v-1 < b^v
  constructor <;> omega

theorem fast_neighbor (hb : 11 ≤ b) (hv : 2 ≤ v) :
    (fastWeight b v).q = (fastWeight b v).n+1 := by
  have pos := (fast_valid hb hv).qpos
  change 0 < b^v at pos
  exact (Nat.sub_add_cancel pos).symm

private theorem twice_sum (n : Nat) : 2 * sumLevels id n = n*(n-1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have le : n ≤ n*n := by
      by_cases hn : n = 0
      · simp [hn]
      · exact Nat.le_mul_of_pos_left _ (by omega)
    rw [sumLevels, id_eq, Nat.mul_add, ih, Nat.add_sub_cancel,
      Nat.mul_sub, Nat.mul_one, Nat.succ_mul n n]
    omega

private theorem digit_loss (neighbor : z.q = z.n+1) {i : Nat} (hi : i < b) :
    z.q^(b-1)*z.q ≤ digit z b i*z.q + i*z.q^(b-1) := by
  have left := Nat.mul_le_mul_right (z.q^(b-1-i)) (power_difference neighbor i)
  have eq : z.q^i*z.q^(b-1-i) = z.q^(b-1) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
  rw [Nat.add_mul, Nat.mul_right_comm (z.q^i), Nat.mul_right_comm (z.n^i),
    Nat.mul_assoc i, eq] at left
  exact left

/-- Summed Bernoulli inequality for all b digits, with no division. -/
theorem digit_total_loss (hz : z.Valid) (neighbor : z.q = z.n+1) (b : Nat) :
    2*b*z.q^(b-1)*z.q ≤ 2*geom z b*z.q + b*(b-1)*z.q^(b-1) := by
  have sums := sumLevels_le (n := b)
    (f := fun _ => z.q^(b-1)*z.q) (g := fun i => digit z b i*z.q + id i*z.q^(b-1))
    (fun _ hi => digit_loss neighbor hi)
  rw [sumLevels_const, sumLevels_plus, sumLevels_mul_right, sumLevels_mul_right,
    sumLevels_digit hz (Nat.le_refl _), before_all] at sums
  have two := Nat.mul_le_mul_left 2 sums
  rw [Nat.mul_add, ← Nat.mul_assoc 2 (sumLevels id b), twice_sum] at two
  simpa only [Nat.mul_assoc] using two

theorem fast_heavy (hb : 11 ≤ b) (hv : 2 ≤ v) :
    let z := fastWeight b v
    (2*b-1)*z.q^(b-1) ≤ 2*geom z b := by
  let z := fastWeight b v
  have hz : z.Valid := fast_valid hb hv
  have loss := digit_total_loss hz (fast_neighbor hb hv) b
  have size : b*(b-1) ≤ z.q :=
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (fast_square hb hv)
  have small := Nat.mul_le_mul_right (z.q^(b-1)) size
  rw [Nat.mul_comm z.q] at small
  change (2*b-1)*z.q^(b-1) ≤ 2*geom z b
  apply Nat.le_of_mul_le_mul_right _ hz.qpos
  rw [Nat.sub_mul, Nat.one_mul, Nat.sub_mul]
  omega

end Classification.General.Mass

import Classification.General.OrderedWeight

/-!
OrderedCharge §2. When extending the digit depth from n to n+1, only
the first A+n−1 suffixes at a new leading digit can lose extra mass.
The rebate keeps the exact one-digit estimate.
-/

namespace Classification.General.OrderedCharge
open Mass

variable {z : Weight} {b A n x y a : Nat}

private theorem prefix_digit (hb : 2 ≤ b) (ha : a < b) (lt : x < a*b^n) :
    digits b x + 1 ≤ a + (b-1)*n := by
  have pos : 0 < b^n := Nat.pow_pos (by omega)
  have div := (Nat.div_lt_iff_lt_mul pos).mpr lt
  have rem := Nat.mod_lt x pos
  have eq := digits_prefix hb (x/b^n) n _ rem
  rw [Nat.mul_comm (x/b^n), Nat.div_add_mod, digits_small hb _ (Nat.lt_trans div ha)] at eq
  have := digits_power_bound hb rem
  omega

private theorem same_prefix (hb : 2 ≤ b) (ha : a < b) (hy : y < b^n)
    (lo : a*b^n ≤ x) (hi : x ≤ a*b^n+y) :
    cost b A (a*b^n+y) x ≤ a+score b A y := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le lo
  have le : t ≤ y := by omega
  have bound := earlier b A le
  rw [cost, digits_prefix hb _ _ _ (Nat.lt_of_le_of_lt le hy), digits_small hb _ ha,
    Nat.add_sub_add_left]
  omega

theorem score_head (hb : 2 ≤ b) (ha : a < b) (hy : y < b^n) (A : Nat) :
    score b A (a*b^n+y) ≤ a+score b A y ∨
    (y < A+n-1 ∧ score b A (a*b^n+y) ≤ a+((b-1)*n-1)) := by
  have noExtra (far : A+n-1 ≤ y) : score b A (a*b^n+y) ≤ a+score b A y := by
    apply score_le
    intro x hx
    rcases Nat.le_total (a*b^n) x with same | before
    · exact same_prefix hb ha hy same hx
    by_cases edge : x = a*b^n
    · exact same_prefix hb ha hy (Nat.le_of_eq edge.symm) hx
    have old := prefix_digit hb ha (Nat.lt_of_le_of_ne before edge)
    have paid := Nat.mul_le_mul (Nat.sub_le b 1)
      (by omega : n ≤ a*b^n+y-x-A)
    unfold cost
    omega
  have upper : score b A (a*b^n+y) ≤ max (a+score b A y) (a+((b-1)*n-1)) := by
    apply score_le
    intro x hx
    by_cases same : a*b^n ≤ x
    · exact Nat.le_trans (same_prefix hb ha hy same hx) (Nat.le_max_left _ _)
    have := prefix_digit hb ha (Nat.lt_of_not_ge same)
    unfold cost
    omega
  by_cases same : score b A (a*b^n+y) ≤ a+score b A y
  · exact Or.inl same
  exact Or.inr ⟨Nat.lt_of_not_ge (fun far => same (noExtra far)), by omega⟩

private theorem scaled_prefix (z : Weight) (ha : a < b) (hx : x ≤ (b-1)*n) :
    scaled z ((b-1)*(n+1)) (a+x) = digit z b a * scaled z ((b-1)*n) x := by
  have eq : (b-1)*(n+1) - (a+x) = (b-1-a)+((b-1)*n-x) := by
    rw [Nat.mul_succ]; omega
  unfold digit scaled
  rw [eq, Nat.pow_add, Nat.pow_add]
  ac_rfl

def missing (z : Weight) (b A n y : Nat) := levelMass z b n y - adjusted z b A n y
def loss (z : Weight) (b A n : Nat) := sumLevels (missing z b A n) (b^n)
def kept (z : Weight) (b A n : Nat) := sumLevels (rowWeight z b A n) (b^n)
def rebate (z : Weight) (b n : Nat) :=
  (z.q^(b-1))^n - scaled z ((b-1)*n) ((b-1)*n-1)

theorem mass_partition (hb : 2 ≤ b) (hz : z.Valid) (A n : Nat) :
    kept z b A n + loss z b A n = (geom z b)^n := by
  rw [kept, loss, ← sumLevels_plus, ← levelMass_total hb hz]
  apply sumLevels_congr
  intro i hi
  rw [rowWeight, if_pos hi, missing, Nat.add_sub_of_le (adjusted_le hb hz hi A)]

theorem carry_bound (hb : 2 ≤ b) (hz : z.Valid) (ha : a < b) (hy : y < b^n) (A : Nat) :
    missing z b A (n+1) (a*b^n+y) ≤ digit z b a *
      (missing z b A n y + if y < A+n-1 then rebate z b n else 0) := by
  have bound {x : Nat} (le : score b A (a*b^n+y) ≤ a+x) (hx : x ≤ (b-1)*n) :
      missing z b A (n+1) (a*b^n+y) ≤
        digit z b a * (levelMass z b n y - scaled z ((b-1)*n) x) := by
    have hi : a+x ≤ (b-1)*(n+1) := by rw [Nat.mul_succ]; omega
    have low := scaled_antitone hz le hi
    rw [scaled_prefix z ha hx] at low
    rw [missing, levelMass_digit hb z ha hy, Nat.mul_sub]
    exact Nat.sub_le_sub_left low _
  rcases score_head hb ha hy A with same | ⟨near, high⟩
  · exact Nat.le_trans (bound same (score_bound hb hy A))
      (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  · rw [if_pos near]
    have le := Nat.sub_le_sub_right (levelMass_le hb hz hy) (scaled z ((b-1)*n) ((b-1)*n-1))
    exact Nat.le_trans (bound high (Nat.sub_le _ _))
      (Nat.mul_le_mul_left _ (Nat.le_trans le (Nat.le_add_left _ _)))

theorem carry_step (hb : 2 ≤ b) (hz : z.Valid) (A n : Nat) :
    loss z b A (n+1) ≤ geom z b * (loss z b A n + (A+n-1)*rebate z b n) := by
  let extra := fun y => if y < A+n-1 then rebate z b n else 0
  rw [loss, Nat.pow_succ', sumLevels_blocks, ← before_all z b,
    ← sumLevels_digit hz (Nat.le_refl b), ← sumLevels_mul_right]
  apply sumLevels_le
  intro a ha
  calc
    _ ≤ sumLevels (fun y => digit z b a * (missing z b A n y + extra y)) (b^n) :=
      sumLevels_le (fun _ hy => carry_bound hb hz ha hy A)
    _ ≤ _ := by
      rw [sumLevels_mul, sumLevels_plus]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (sum_initial_le _ _ _) _)

theorem loss_zero (b A : Nat) (z : Weight) : loss z b A 0 = 0 := by
  have zero : score b A 0 = 0 := by
    change cost b A 0 0 = 0
    simp [cost, digits_zero]
  simp [loss, sumLevels, missing, levelMass, adjusted, scaled, zero, digits_zero]

theorem loss_one (hb : 2 ≤ b) (hz : z.Valid) (A : Nat) : loss z b A 1 = 0 := by
  have h := carry_step hb hz A 0
  simpa [loss_zero, rebate, scaled] using h

theorem loss_two (hb : 2 ≤ b) (hz : z.Valid) (A : Nat) :
    loss z b A 2 ≤ geom z b * (A*rebate z b 1) := by
  simpa only [loss_one hb hz, Nat.add_sub_cancel, Nat.zero_add] using carry_step hb hz A 1

end Classification.General.OrderedCharge

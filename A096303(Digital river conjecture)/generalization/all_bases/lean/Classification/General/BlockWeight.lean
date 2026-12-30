import Classification.General.OrderedCarry
import Classification.General.OrderedWide

/-!
BlockPotentials §2. The spatial weight of block q is r to the maximum
of s(x)−2(b−1)(q−x) over earlier blocks x, on a common integer scale.
-/
namespace Classification.General.Block
open Mass

def cost (b q x : Nat) := digits b x - 2*(b-1)*(q-x)

private def best (b q : Nat) : Nat → Nat
  | 0 => cost b q 0
  | x+1 => max (best b q x) (cost b q (x+1))

def score (b q : Nat) := best b q q
def spatial (z : Weight) (b n q : Nat) := scaled z ((b-1)*n) (score b q)
def lost (z : Weight) (b n q : Nat) := levelMass z b n q - spatial z b n q
def loss (z : Weight) (b n : Nat) := sumLevels (lost z b n) (b^n)
def mass (z : Weight) (b n : Nat) := sumLevels (spatial z b n) (b^n)

variable {b n q x y a t m : Nat} {z : Weight}

theorem score_le (test : ∀ x ≤ q, cost b q x ≤ m) : score b q ≤ m := by
  suffices ∀ k ≤ q, best b q k ≤ m from this _ (Nat.le_refl _)
  intro k le
  induction k with
  | zero => exact test 0 le
  | succ k ih => exact Nat.max_le.mpr ⟨ih (by omega), test _ le⟩

theorem earlier (b : Nat) (hx : x ≤ q) : digits b x ≤ score b q + 2*(b-1)*(q-x) := by
  have lower : ∀ k ≥ x, cost b q x ≤ best b q k := by
    intro k hk
    induction k with
    | zero => rw [show x = 0 by omega]; exact Nat.le_refl _
    | succ k ih =>
      rw [best]
      rcases Nat.lt_or_eq_of_le hk with lt | rfl
      · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)
      · exact Nat.le_max_right _ _
  exact Nat.sub_le_iff_le_add.mp (lower q hx)

theorem own (b q : Nat) : digits b q ≤ score b q := by
  simpa using earlier b (Nat.le_refl q)

theorem score_bound (hb : 2 ≤ b) (hq : q < b^n) : score b q ≤ (b-1)*n := by
  apply score_le
  intro x hx
  exact Nat.le_trans (Nat.sub_le _ _) (digits_power_bound hb (Nat.lt_of_le_of_lt hx hq))

theorem spatial_le (hb : 2 ≤ b) (hz : z.Valid) (hq : q < b^n) :
    spatial z b n q ≤ levelMass z b n q :=
  scaled_antitone hz (own b q) (score_bound hb hq)

theorem partition (hb : 2 ≤ b) (hz : z.Valid) (n : Nat) :
    mass z b n + loss z b n = (geom z b)^n := by
  rw [mass, loss, ← sumLevels_plus, ← levelMass_total hb hz]
  apply sumLevels_congr
  intro i hi
  exact Nat.add_sub_of_le (spatial_le hb hz hi)

/-- Only suffixes with 2(y+1) < n can incur a new loss. -/
theorem score_prefix (hb : 2 ≤ b) (ha : a < b) (hy : y < b^n)
    (far : (n-1)/2 ≤ y) : score b (a*b^n+y) ≤ a+score b y := by
  apply score_le
  intro x hx
  by_cases same : a*b^n ≤ x
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le same
    have le : u ≤ y := by omega
    have raw := earlier b le
    rw [cost, digits_prefix hb _ _ _ (Nat.lt_of_le_of_lt le hy), digits_small hb _ ha,
      Nat.add_sub_add_left]
    omega
  have bp : 0 < b^n := Nat.pow_pos (by omega)
  have index : x/b^n < a := (Nat.div_lt_iff_lt_mul bp).mpr (by omega)
  have rem := Nat.mod_lt x bp
  have eq := digits_prefix hb (x/b^n) n _ rem
  rw [Nat.mul_comm (x/b^n), Nat.div_add_mod, digits_small hb (x/b^n) (by omega)] at eq
  have size := digits_power_bound hb rem
  have paid := Nat.mul_le_mul_left (b-1)
    (by omega : n ≤ 2*(a*b^n+y-x))
  rw [← Nat.mul_assoc, Nat.mul_comm (b-1) 2] at paid
  unfold cost
  omega

theorem lost_prefix (hb : 2 ≤ b) (hz : z.Valid) (ha : a < b) (hy : y < b^n) :
    lost z b (n+1) (a*b^n+y) ≤ digit z b a *
      (lost z b n y + if y < (n-1)/2 then (z.q^(b-1))^n else 0) := by
  rw [lost, levelMass_digit hb z ha hy]
  split
  · exact Nat.le_trans (Nat.sub_le _ _)
      (Nat.mul_le_mul_left _ (Nat.le_trans (levelMass_le hb hz hy) (Nat.le_add_left _ _)))
  · next far =>
    have high := score_bound hb hy
    have le : a+score b y ≤ (b-1)*(n+1) := by rw [Nat.mul_succ]; omega
    have lower := scaled_antitone hz (score_prefix hb ha hy (by omega)) le
    have eq : scaled z ((b-1)*(n+1)) (a+score b y) = digit z b a * spatial z b n y := by
      have split : (b-1)*(n+1)-(a+score b y) = (b-1-a)+((b-1)*n-score b y) := by
        rw [Nat.mul_succ]; omega
      unfold digit spatial scaled
      rw [split, Nat.pow_add, Nat.pow_add]
      ac_rfl
    rw [eq] at lower
    rw [Nat.add_zero (lost z b n y), lost, Nat.mul_sub]
    exact Nat.sub_le_sub_left lower _

theorem loss_step (hb : 2 ≤ b) (hz : z.Valid) (n : Nat) :
    loss z b (n+1) ≤ geom z b * (loss z b n + ((n-1)/2)*(z.q^(b-1))^n) := by
  let extra := fun y => if y < (n-1)/2 then (z.q^(b-1))^n else 0
  rw [loss, Nat.pow_succ', sumLevels_blocks, ← before_all z b,
    ← sumLevels_digit hz (Nat.le_refl b), ← sumLevels_mul_right]
  apply sumLevels_le
  intro a ha
  calc
    _ ≤ sumLevels (fun y => digit z b a * (lost z b n y + extra y)) (b^n) :=
      sumLevels_le (fun _ hy => lost_prefix hb hz ha hy)
    _ ≤ _ := by
      rw [sumLevels_mul, sumLevels_plus]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (sum_initial_le _ _ _) _)

theorem loss_zero (b : Nat) (z : Weight) : loss z b 0 = 0 := by
  have zero : score b 0 = 0 := by
    change cost b 0 0 = 0
    simp [cost, digits_zero]
  simp [loss, sumLevels, lost, levelMass, spatial, scaled, zero, digits_zero]

/-- A charge from q to q+t costs at most R^t times the original
    unmodified row weight. -/
theorem spatial_price (hb : 2 ≤ b) (hz : z.Valid) (inside : q+t < b^n) :
    spatial z b n (q+t) * (z.n^(2*(b-1)))^t ≤
      levelMass z b n q * (z.q^(2*(b-1)))^t := by
  have high := score_bound hb inside
  have prev := earlier b (Nat.le_add_right q t)
  rw [Nat.add_sub_cancel_left] at prev
  have hq := digits_power_bound hb (by omega : q < b^n)
  let k := 2*(b-1)*t
  have cmp := scaled_antitone hz prev (Nat.add_le_add_right high k)
  have l := scaled_pad z high k 0
  have r := scaled_pad z hq 0 k
  simp only [Nat.add_zero, Nat.zero_add, Nat.pow_zero, Nat.mul_one, Nat.one_mul] at l r
  rw [l, r] at cmp
  rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm, Nat.mul_comm (levelMass z b n q)]
  exact cmp

end Classification.General.Block

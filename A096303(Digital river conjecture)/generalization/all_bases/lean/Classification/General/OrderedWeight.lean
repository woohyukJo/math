import Classification.General.JumpMass

/-!
OrderedCharge §§2–3. The minimum of the weighted rows is represented
by the maximum of their integer exponents. Row weights use the same
common denominator as levelMass, and the integral uses one cell for
each unit of the potential denominator.
-/

namespace Classification.General.OrderedCharge
open Mass

def weight (b : Nat) : Weight := ⟨b-1, b⟩

theorem valid {b : Nat} (hb : 2 ≤ b) : (weight b).Valid := by
  change 0 < b-1 ∧ b-1 < b
  constructor <;> omega

def cost (b A q x : Nat) := digits b x - b*(q-x-A)

private def highest (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | n+1 => max (highest f n) (f (n+1))

def score (b A q : Nat) := highest (cost b A q) q

def adjusted (z : Weight) (b A n q : Nat) := scaled z ((b-1)*n) (score b A q)

/-- Only rows in the power being tested are counted. Shifted potential
    endpoints can extend past the last such row. -/
def rowWeight (z : Weight) (b A n q : Nat) :=
  if q < b^n then adjusted z b A n q else 0

def integral (z : Weight) (b A n S v : Nat) :=
  sumLevels (fun t => rowWeight z b A n (t/S)) v

variable {b A n q x y i j m S u v : Nat} {z : Weight}

private theorem highest_le {f : Nat → Nat} (h : ∀ x ≤ n, f x ≤ m) : highest f n ≤ m := by
  induction n with
  | zero => exact h 0 (Nat.le_refl _)
  | succ n ih =>
    rw [highest, Nat.max_le]
    exact ⟨ih (fun x hx => h x (by omega)), h _ (Nat.le_refl _)⟩

private theorem below_highest (f : Nat → Nat) (h : x ≤ n) : f x ≤ highest f n := by
  induction n with
  | zero => rw [show x = 0 by omega]; exact Nat.le_refl _
  | succ n ih =>
    rw [highest]
    rcases Nat.lt_or_eq_of_le h with lt | rfl
    · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)
    · exact Nat.le_max_right _ _

theorem score_le (h : ∀ x ≤ q, cost b A q x ≤ m) : score b A q ≤ m :=
  highest_le h

theorem earlier (b A : Nat) (hx : x ≤ q) :
    digits b x ≤ score b A q + b*(q-x-A) := by
  exact Nat.sub_le_iff_le_add.mp (below_highest (cost b A q) hx)

theorem own (b A q : Nat) : digits b q ≤ score b A q := by
  simpa using earlier b A (Nat.le_refl q)

theorem score_bound (hb : 2 ≤ b) (hq : q < b^n) (A : Nat) : score b A q ≤ (b-1)*n := by
  apply score_le
  intro x hx
  exact Nat.le_trans (Nat.sub_le _ _) (digits_power_bound hb (Nat.lt_of_le_of_lt hx hq))

theorem adjusted_le (hb : 2 ≤ b) (hz : z.Valid) (hq : q < b^n) (A : Nat) :
    adjusted z b A n q ≤ levelMass z b n q :=
  scaled_antitone hz (own b A q) (score_bound hb hq A)

theorem row_le (hb : 2 ≤ b) (hz : z.Valid) (hi : i ≤ A) :
    rowWeight z b A n (q+i) ≤ levelMass z b n q := by
  rw [rowWeight]
  split
  · next inside =>
    have prev := earlier b A (Nat.le_add_right q i)
    rw [show q+i-q-A = 0 by omega, Nat.mul_zero, Nat.add_zero] at prev
    exact scaled_antitone hz prev (score_bound hb inside A)
  · exact Nat.zero_le _

theorem row_price (hb : 2 ≤ b) (hz : z.Valid) (hq : q < b^n) (A i : Nat) :
    rowWeight z b A n (q+i) * (z.n^b)^(i-A) ≤
      levelMass z b n q * (z.q^b)^(i-A) := by
  rw [rowWeight]
  split
  · next inside =>
    let k := b*(i-A)
    have prev := earlier b A (Nat.le_add_right q i)
    rw [Nat.add_sub_cancel_left] at prev
    have high := score_bound hb inside A
    have cmp := scaled_antitone hz prev (Nat.add_le_add_right high k)
    have l := scaled_pad z high k 0
    have r := scaled_pad z (digits_power_bound hb hq) 0 k
    simp only [Nat.add_zero, Nat.zero_add, Nat.pow_zero, Nat.mul_one, Nat.one_mul] at l r
    rw [l, r] at cmp
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm, Nat.mul_comm (levelMass z b n q)]
    exact cmp
  · simp

theorem integral_mono (z : Weight) (b A n S : Nat) (le : u ≤ v) :
    integral z b A n S u ≤ integral z b A n S v :=
  sumLevels_mono _ le

theorem integral_full (hS : 0 < S) (z : Weight) (b A n q : Nat) :
    integral z b A n S (q*S) = S * sumLevels (rowWeight z b A n) q := by
  rw [integral, sumLevels_blocks, ← sumLevels_mul]
  apply sumLevels_congr
  intro i _
  rw [← sumLevels_const (rowWeight z b A n i) S]
  apply sumLevels_congr
  intro t ht
  rw [Nat.mul_comm i S, Nat.mul_add_div hS, Nat.div_eq_of_lt ht, Nat.add_zero]

theorem integral_bound (hb : 2 ≤ b) (hz : z.Valid) (hS : 0 < S)
    (lo : q*S ≤ u) (hi : v ≤ (q+A+1)*S) :
    integral z b A n S v ≤ integral z b A n S u + (v-u)*levelMass z b n q := by
  by_cases le : v ≤ u
  · exact Nat.le_trans (integral_mono _ _ _ _ _ le) (Nat.le_add_right _ _)
  have split := sumLevels_split (fun t => rowWeight z b A n (t/S)) u (v-u)
  rw [Nat.add_sub_of_le (by omega : u ≤ v)] at split
  unfold integral
  rw [split, ← sumLevels_const]
  apply Nat.add_le_add_left
  apply sumLevels_le
  intro t ht
  have low : q ≤ (u+t)/S := (Nat.le_div_iff_mul_le hS).mpr (by omega)
  have high : (u+t)/S < q+A+1 := (Nat.div_lt_iff_lt_mul hS).mpr (by omega)
  obtain ⟨i, eq⟩ := Nat.exists_eq_add_of_le low
  rw [eq]
  exact row_le hb hz (by omega)

end Classification.General.OrderedCharge

import Classification.General.MassGrid
import Classification.General.LeftBlock

/-!
Unnormalized integer masses for LinearComparison §1. The common
denominator for point weights at depth p is q^((b-1)*p).
-/

namespace Classification.General.Mass

/-- Sum over the half-open interval [0,n). -/
def sumLevels (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sumLevels f n + f n

variable {f g : Nat → Nat} {m n b p K i : Nat} {z : Weight}

theorem sumLevels_congr (h : ∀ j, j < n → f j = g j) : sumLevels f n = sumLevels g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumLevels, sumLevels, ih (fun j hj => h j (by omega)), h n (by omega)]

theorem sumLevels_le (h : ∀ j, j < n → f j ≤ g j) : sumLevels f n ≤ sumLevels g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [sumLevels, sumLevels]
    exact Nat.add_le_add (ih (fun j hj => h j (by omega))) (h n (by omega))

theorem sumLevels_split (f : Nat → Nat) (m n : Nat) :
    sumLevels f (m+n) = sumLevels f m + sumLevels (fun j => f (m+j)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ, sumLevels, ih, sumLevels, Nat.add_assoc]

theorem sumLevels_mono (f : Nat → Nat) (h : m ≤ n) : sumLevels f m ≤ sumLevels f n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [sumLevels_split]
  exact Nat.le_add_right _ _

theorem sumLevels_plus (f g : Nat → Nat) (n : Nat) :
    sumLevels (fun j => f j + g j) n = sumLevels f n + sumLevels g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumLevels, ih]; omega

theorem sumLevels_mul (a : Nat) (f : Nat → Nat) (n : Nat) :
    sumLevels (fun j => a * f j) n = a * sumLevels f n := by
  induction n with
  | zero => simp [sumLevels]
  | succ n ih => rw [sumLevels, ih, sumLevels, Nat.mul_add]

theorem sumLevels_mul_right (f : Nat → Nat) (a n : Nat) :
    sumLevels (fun j => f j * a) n = sumLevels f n * a := by
  simp only [Nat.mul_comm _ a, sumLevels_mul]

theorem sumLevels_const (a n : Nat) : sumLevels (fun _ => a) n = n * a := by
  induction n with
  | zero => simp [sumLevels]
  | succ n ih => rw [sumLevels, ih, Nat.succ_mul]

theorem sumLevels_blocks (f : Nat → Nat) (m n : Nat) :
    sumLevels f (m*n) = sumLevels (fun i => sumLevels (fun j => f (i*n+j)) n) m := by
  induction m with
  | zero => simp [sumLevels]
  | succ m ih => rw [Nat.succ_mul, sumLevels_split, ih, sumLevels]

/-- Digit weights on an initial interval agree with the grid numerator. -/
theorem sumLevels_digit (hz : z.Valid) (hi : i ≤ b) :
    sumLevels (digit z b) i = before z b i := by
  induction i with
  | zero => exact (before_zero z b).symm
  | succ i ih => rw [sumLevels, ih (by omega), before_succ hz hi]

def levelMass (z : Weight) (b p y : Nat) := scaled z ((b-1)*p) (digits b y)

theorem levelMass_le (hb : 2 ≤ b) (hz : z.Valid) {y : Nat} (hy : y < b^p) :
    levelMass z b p y ≤ (z.q^(b-1))^p := by
  have hl := scaled_antitone hz (Nat.zero_le _) (digits_power_bound hb hy)
  simpa [levelMass, scaled, Nat.pow_mul] using hl

theorem levelMass_digit (hb : 2 ≤ b) (z : Weight) {a y : Nat}
    (ha : a < b) (hy : y < b^p) :
    levelMass z b (p+1) (a*b^p+y) = digit z b a * levelMass z b p y := by
  have hd := digits_power_bound hb hy
  have heq : (b-1)*(p+1) - (a + digits b y) = (b-1-a) + ((b-1)*p - digits b y) := by
    rw [Nat.mul_succ]
    omega
  unfold levelMass digit scaled
  rw [digits_prefix hb _ _ _ hy, digits_small hb _ ha, heq, Nat.pow_add, Nat.pow_add]
  ac_rfl

theorem levelMass_scale (hb : 2 ≤ b) (z : Weight) {y : Nat} (hy : y < b^p) (k : Nat) :
    levelMass z b (p+k) y = levelMass z b p y * (z.q^(b-1))^k := by
  have hd := digits_power_bound hb hy
  have heq : (b-1)*(p+k) - digits b y = ((b-1)*p - digits b y) + (b-1)*k := by
    rw [Nat.mul_add]
    omega
  unfold levelMass scaled
  rw [heq, Nat.pow_add, Nat.pow_mul _ (b-1) k, Nat.mul_assoc]

/-- Sum complete blocks with leading digits from zero through i-1. -/
theorem levelMass_blocks (hb : 2 ≤ b) (hz : z.Valid) (hi : i ≤ b) (p : Nat) :
    sumLevels (levelMass z b (p+1)) (i*b^p) =
      before z b i * sumLevels (levelMass z b p) (b^p) := by
  rw [sumLevels_blocks, ← sumLevels_digit hz hi, ← sumLevels_mul_right]
  apply sumLevels_congr
  intro a ha
  rw [← sumLevels_mul]
  exact sumLevels_congr (fun _ hy => levelMass_digit hb z (by omega) hy)

/-- The total weight on p digits is exactly the p-th power of the
one-digit total. -/
theorem levelMass_total (hb : 2 ≤ b) (hz : z.Valid) (p : Nat) :
    sumLevels (levelMass z b p) (b^p) = (geom z b)^p := by
  induction p with
  | zero => simp [sumLevels, levelMass, scaled, digits_zero]
  | succ p ih =>
    rw [Nat.pow_succ', levelMass_blocks hb hz (Nat.le_refl b), before_all, ih, Nat.pow_succ']

/-- Partial level sums agree exactly with the cumulative mass used in the
grid certificates, including both endpoints. -/
theorem levelMass_cumulative (hb : 2 ≤ b) (hz : z.Valid) (hi : i ≤ b^p) :
    sumLevels (levelMass z b p) i = cumulative z b p i := by
  induction p generalizing i with
  | zero =>
    rw [Nat.pow_zero] at hi
    rcases Nat.le_iff_lt_or_eq.mp hi with h | h
    · rw [show i = 0 by omega, cumulative_zero, sumLevels]
    · rw [h]
      simp [sumLevels, cumulative, levelMass, scaled, digits_zero]
  | succ p ih =>
    have hp : 0 < b^p := Nat.pow_pos (by omega)
    by_cases htop : i = b^(p+1)
    · rw [htop, levelMass_total hb hz, cumulative_top z (by omega)]
    have ha : i / b^p < b := by
      apply (Nat.div_lt_iff_lt_mul hp).mpr
      rw [← Nat.pow_succ']
      exact Nat.lt_of_le_of_ne hi htop
    have hr := Nat.mod_lt i hp
    have heq : i = i / b^p * b^p + i % b^p := by
      rw [Nat.mul_comm, Nat.div_add_mod]
    conv => lhs; arg 2; rw [heq]
    rw [sumLevels_split, levelMass_blocks hb hz (Nat.le_of_lt ha), levelMass_total hb hz,
        cumulative, ← ih (Nat.le_of_lt hr), ← sumLevels_mul]
    exact congrArg (_ + ·) (sumLevels_congr (fun _ hy =>
      levelMass_digit hb z ha (Nat.lt_trans hy hr)))

end Classification.General.Mass

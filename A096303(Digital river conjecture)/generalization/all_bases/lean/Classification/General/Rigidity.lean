import Classification.General.ExtremalCell
import Classification.General.AlignedPrice

/-!
Two terminating levels determine a line on a mass-affine interval.
All inputs use a common power of b as denominator. Refining that power
preserves the proportions, so only integer digit sums are required.
-/
namespace Classification.General.Rigidity

open Mass
variable {b x y u j k l h v w : Nat} {z : Weight}

private theorem digit_zero (hb : 2 ≤ b) (eq : digits b x = 0) : x = 0 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hx : x = 0
    · exact hx
    rw [digits_eq hb] at eq
    have hd := ih _ (Nat.div_lt_self (by omega) hb) (by omega)
    have := Nat.div_add_mod x b
    rw [hd,Nat.mul_zero] at this
    omega

theorem digit_one (hb : 2 ≤ b) (eq : digits b x = 1) : ∃ d : Nat, x = b^d := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    have hx : 0 < x := by
      by_cases hz : x = 0
      · rw [hz,digits_zero] at eq
        omega
      omega
    rw [digits_eq hb] at eq
    have split := Nat.div_add_mod x b
    by_cases zero : x%b = 0
    · obtain ⟨d,h⟩ := ih _ (Nat.div_lt_self hx hb) (by omega)
      exact ⟨d+1,by rw [Nat.pow_succ',← h]; omega⟩
    have ht := digit_zero (x:=x/b) hb (by omega)
    rw [ht,Nat.mul_zero] at split
    exact ⟨0,by rw [Nat.pow_zero]; omega⟩

theorem no_carry (hb : 2 ≤ b) (aligned : b^l ∣ x) (small : w < b^l) :
    digits b (x+w) = digits b x + digits b w := by
  obtain ⟨p,hp⟩ := aligned
  rw [hp,Nat.mul_comm _ p,digits_prefix hb _ _ _ small,digits_shift hb]

/-- A single comparison at a minimizing level. A positive increment
with at most one new digit unit is exactly one power of the base. -/
theorem matching_length (hb : 2 ≤ b) (hy : b^(j+1) ∣ y) (hu : b^l ∣ u)
    (pos : 0 < w) (small : w < b^l)
    (least : digits b y + digits b (u+w) ≤ digits b (y+b^j) + digits b u) :
    ∃ k < l, w = b^k ∧ b^k ∣ u := by
  have less : b^j < b^(j+1) := (Nat.pow_lt_pow_iff_right hb).mpr (by omega)
  have one : digits b (b^j) = 1 := by
    simpa [digits_small hb 1 hb] using digits_shift hb 1 j
  rw [no_carry hb hu small,no_carry hb hy less,one] at least
  have hn : digits b w ≠ 0 := fun e => Nat.ne_of_gt pos (digit_zero hb e)
  obtain ⟨k,rfl⟩ := digit_one (x:=w) hb (by omega)
  have lt := (Nat.pow_lt_pow_iff_right hb).mp small
  exact ⟨k,lt,rfl,Nat.dvd_trans (Nat.pow_dvd_pow b (Nat.le_of_lt lt)) hu⟩

def inc (z : Weight) (b h y v : Nat) : Nat :=
  cumulative z b h (y+v) - cumulative z b h y

/-- The prefix cancels from normalized increments in an aligned cell. -/
theorem inc_profile (hb : 2 ≤ b) (hz : z.Valid)
    (hy : b^j ∣ y) (endY : y+b^j ≤ b^h) (hv : v ≤ b^j) :
    inc z b h y v * (geom z b)^j =
      inc z b h y (b^j) * cumulative z b j v := by
  have hj : j ≤ h := (Nat.pow_le_pow_iff_right hb).mp (by omega)
  obtain ⟨a,ha⟩ := hy
  rw [Nat.mul_comm] at ha
  rw [ha,← Nat.succ_mul,← Nat.pow_sub_mul_pow b hj] at endY
  have pos : 0 < b := by omega
  have bound : a < b^(h-j) := Nat.le_of_mul_le_mul_right endY (Nat.pow_pos pos)
  obtain ⟨w,_,rule⟩ := ExtremalCell.prefix_factor hz pos bound j
  rw [Nat.sub_add_cancel hj] at rule
  rw [inc,inc,ha,rule v hv,rule _ (Nat.le_refl _),Nat.add_sub_cancel_left,
    Nat.add_sub_cancel_left,cumulative_top z pos]
  ac_rfl

theorem cumulative_injective {p : Nat} (hb : 2 ≤ b) (hz : z.Valid)
    (hv : v ≤ b^p) (hw : w ≤ b^p)
    (eq : cumulative z b p v = cumulative z b p w) : v = w := by
  rcases Nat.lt_trichotomy v w with lt | eq' | gt
  · exact False.elim ((Nat.ne_of_lt (cumulative_strict hz (by omega) lt hw)) eq)
  · exact eq'
  · exact False.elim ((Nat.ne_of_lt (cumulative_strict hz (by omega) gt hv)) eq.symm)

/-- Equal mass fractions inside two aligned cells imply equal ordinary
fractions there. The two scales j and k need not be comparable a priori. -/
theorem equal_fractions (hb : 2 ≤ b) (hz : z.Valid)
    (hy : b^j ∣ y) (endY : y+b^j ≤ b^h) (hu : b^k ∣ u) (endU : u+b^k ≤ b^h)
    (hv : v ≤ b^j) (hw : w ≤ b^k)
    (same : inc z b h y v * inc z b h u (b^k) = inc z b h u w * inc z b h y (b^j)) :
    v*b^k = w*b^j := by
  have pos : 0 < b := by omega
  have left := inc_profile hb hz hy endY hv
  have right := inc_profile hb hz hu endU hw
  have hi : 0 < inc z b h y (b^j) :=
    Nat.sub_pos_of_lt (cumulative_strict hz pos (Nat.lt_add_of_pos_right (Nat.pow_pos pos)) endY)
  have hj : 0 < inc z b h u (b^k) :=
    Nat.sub_pos_of_lt (cumulative_strict hz pos (Nat.lt_add_of_pos_right (Nat.pow_pos pos)) endU)
  apply cumulative_injective (p:=j+k) hb hz
  · rw [Nat.pow_add]
    exact Nat.mul_le_mul_right _ hv
  · rw [Nat.add_comm,Nat.pow_add]
    exact Nat.mul_le_mul_right _ hw
  rw [cumulative_refine z pos hv, Nat.add_comm j k, cumulative_refine z pos hw]
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hi hj)
  generalize inc z b h y v = a, inc z b h u w = c,
    inc z b h y (b^j) = a₀, inc z b h u (b^k) = c₀,
    cumulative z b j v = v', cumulative z b k w = w',
    geom z b ^ j = gj, geom z b ^ k = gk at left right same ⊢
  calc
    _ = (a₀*v')*c₀*gk := by ac_rfl
    _ = a*c₀*gj*gk := by rw [← left]; ac_rfl
    _ = (c*gk)*a₀*gj := by rw [same]; ac_rfl
    _ = _ := by rw [right]; ac_rfl

/-- Rigidity on the common grid. The coefficient at y is no larger
than at the single comparison level y+b^j. Once the two boundary pairs
and the proportionality of mass are known, every intermediate pair on
the given relation must lie on a line of slope b^(j−k). -/
theorem two_levels (hb : 2 ≤ b) (hz : z.Valid) {relation : Nat → Nat → Prop}
    (hy : b^(j+1) ∣ y) (hu : b^l ∣ u) (pos : 0 < w) (small : w < b^l)
    (endY : y+b^j ≤ b^h) (endU : u+w ≤ b^h)
    (least : digits b y + digits b (u+w) ≤ digits b (y+b^j) + digits b u)
    (law : ∀ a t, a ≤ b^j → t ≤ w → relation (y+a) (u+t) →
      inc z b h y a * inc z b h u w = inc z b h u t * inc z b h y (b^j)) :
    ∃ k < l, w = b^k ∧ b^k ∣ u ∧
      ∀ a t, a ≤ b^j → t ≤ w → relation (y+a) (u+t) → a*b^k = t*b^j := by
  obtain ⟨k,lt,rfl,div⟩ := matching_length hb hy hu pos small least
  have align := Nat.dvd_trans (Nat.pow_dvd_pow b (Nat.le_succ j)) hy
  exact ⟨k,lt,rfl,div,fun a t ha ht p =>
    equal_fractions hb hz align endY div endU ha ht (law a t ha ht p)⟩

/-- A mass-proportional relation containing the two marked pairs is a
line throughout that cell, with the exact price of the aligned line.
All comparisons are in a single integer grid of arbitrary depth h. -/
theorem line_and_price {r : Request} {P Q : Nat} (hb : 2 ≤ r.b) (hz : z.Valid) (A : Int)
    (positive : 0 < Q) {rel : Nat → Nat → Prop}
    (hy : r.b^(j+1) ∣ y) (hu : r.b^l ∣ u) (pos : 0 < w) (small : w < r.b^l)
    (endY : y+r.b^j ≤ r.b^h) (endU : u+w ≤ r.b^h)
    (least : digits r.b y + digits r.b (u+w) ≤ digits r.b (y+r.b^j) + digits r.b u)
    (last : rel (y+r.b^j) (u+w))
    (law : ∀ a t, a ≤ r.b^j → t ≤ w → rel (y+a) (u+t) →
      Q * inc z r.b h y a = P * inc z r.b h u t) :
    ∃ k < l, w = r.b^k ∧ 0 < P ∧
      P * (AlignedPrice.price r z A y j u k).den =
        Q * (AlignedPrice.price r z A y j u k).num ∧
      ∀ a t, a ≤ r.b^j → t ≤ w → rel (y+a) (u+t) → a*r.b^k = t*r.b^j := by
  have top := law _ _ (Nat.le_refl _) (Nat.le_refl _) last
  have normalized (a t) (ha : a ≤ r.b^j) (ht : t ≤ w) (point : rel (y+a) (u+t)) :
      inc z r.b h y a * inc z r.b h u w = inc z r.b h u t * inc z r.b h y (r.b^j) := by
    apply Nat.eq_of_mul_eq_mul_left positive
    rw [← Nat.mul_assoc, law a t ha ht point, Nat.mul_left_comm Q, top]
    ac_rfl
  obtain ⟨k,lt,rfl,div,segment⟩ := two_levels hb hz hy hu pos small endY endU least normalized
  obtain ⟨hp,price⟩ := AlignedPrice.proportional hb hz A
    (Nat.dvd_trans (Nat.pow_dvd_pow _ (Nat.le_succ _)) hy) div endY endU positive top
  exact ⟨k,lt,rfl,hp,price,segment⟩

end Classification.General.Rigidity

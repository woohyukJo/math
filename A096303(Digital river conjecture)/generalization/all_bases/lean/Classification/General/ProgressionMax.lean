import Classification.General.LeftBlock
import Classification.General.TerminatingLimit

/-!
The exact progression maximum of SuffixEntrance §3, formula (3).
An improvement over the final value must gain at least one full digit
modulus. The highest differing digit bounds the number of possible
predecessors, including when a fifth digit is present.
-/

namespace Classification.General.PeakWord

variable {b x y D k : Nat}

private theorem positive_gap (lt : y < x) (same : y%D = x%D) :
    y + D ≤ x := by
  have hy := Nat.mod_add_div y D
  have hx := Nat.mod_add_div x D
  have hdiv : y / D < x / D := Nat.lt_of_mul_lt_mul_left (a := D) (by omega)
  have gap := Nat.mul_le_mul_left D hdiv
  rw [Nat.mul_succ] at gap
  omega

private theorem prev_mod (le : k ≤ x) (hd : D ∣ k) : (x-k)%D = x%D := by
  calc
    _ = (x-k+k)%D := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.add_zero, Nat.mod_mod]
    _ = _ := by rw [Nat.sub_add_cancel le]

private theorem improved (hb : 2 ≤ b) (same : y%(b-1) = x%(b-1))
    (lt : x + digits b x < y + digits b y) :
    x + digits b x + (b-1) ≤ y + digits b y := by
  apply positive_gap lt
  rw [Nat.add_mod, Nat.add_mod y, digits_mod hb, digits_mod hb, same]

private theorem remainder_order {Q : Nat} (lt : y < x) (eq : y/Q = x/Q) : y%Q < x%Q := by
  have hy := Nat.mod_add_div y Q
  have hx := Nat.mod_add_div x Q
  rw [eq] at hy
  omega

/-- If x has at most k+1 digits, the loss of digit sum on increasing
from y to x is strictly less than k times the digit modulus. -/
theorem digit_loss_lt (hb : 2 ≤ b) (lt : y < x) (hx : x < b^(k+1)) :
    digits b y < digits b x + (b-1)*k := by
  have hp : 0 < b^k := Nat.pow_pos (by omega)
  have hxq : x / b^k < b := by
    rw [Nat.pow_succ'] at hx
    exact (Nat.div_lt_iff_lt_mul hp).mpr hx
  have hyq : y / b^k ≤ x / b^k :=
    (Nat.le_div_iff_mul_le hp).mpr (Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.le_of_lt lt))
  have cap := digits_power_bound hb (Nat.mod_lt y hp)
  rw [TerminatingLimit.digits_split hb y k, TerminatingLimit.digits_split hb x k,
      digits_small hb _ (Nat.lt_of_le_of_lt hyq hxq), digits_small hb _ hxq]
  by_cases same : y / b^k = x / b^k
  · have rem := remainder_order lt same
    have pos := Nat.pos_of_ne_zero (fun h : digits b (x%b^k) = 0 =>
      Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) rem)
        ((TerminatingLimit.digits_zero_iff hb _).mp h))
    omega
  omega

/- The four-digit case can improve only at a crossing of a multiple of
b³, and only the immediately preceding progression point can do so. -/
private theorem four_location (hb : 2 ≤ b) (hx : x < b^4) (hy : y ≤ x)
    (same : y%(b-1) = x%(b-1)) (better : x + digits b x < y + digits b y) :
    y + (b-1) = x ∧ b^3 ≤ x ∧ x % b^3 < b-1 := by
  have lt : y < x := by
    by_cases he : y = x
    · rw [he] at better
      omega
    omega
  have step := positive_gap lt same
  have gain := improved hb same better
  have loss := digit_loss_lt (k := 3) hb lt hx
  have gap : y + (b-1) = x := by
    by_cases large : y + (b-1) < x
    · have hmod : (y+(b-1))%(b-1) = x%(b-1) := by rw [Nat.add_mod_right, same]
      have := positive_gap large hmod
      omega
    omega
  have hp : 0 < b^3 := Nat.pow_pos (by omega)
  have hle : y / b^3 ≤ x / b^3 :=
    (Nat.le_div_iff_mul_le hp).mpr (Nat.le_trans (Nat.div_mul_le_self _ _) hy)
  have cross : y / b^3 < x / b^3 := by
    by_cases eq : y / b^3 = x / b^3
    · have lo := digit_loss_lt (k := 2) hb (remainder_order lt eq) (Nat.mod_lt x hp)
      have split := TerminatingLimit.digits_split hb y 3
      rw [eq] at split
      have := TerminatingLimit.digits_split hb x 3
      omega
    omega
  have start := (Nat.div_lt_iff_lt_mul hp).mp cross
  have bound := Nat.div_mul_le_self x (b^3)
  have rem := Nat.mod_add_div x (b^3)
  rw [Nat.mul_comm (b^3)] at rem
  have hpos := Nat.le_mul_of_pos_left (b^3) (Nat.lt_of_le_of_lt (Nat.zero_le _) cross)
  exact ⟨gap, by omega, by omega⟩

/- At x = p*b³+u with u < b-1, subtracting b-1 borrows through the
three low digits. Complementation calculates the exact improvement. -/
private theorem borrow_value (hb : 2 ≤ b) (hx : x < b^4)
    (layer : b^3 ≤ x) (early : x % b^3 < b-1) :
    b-1 ≤ x ∧ (x-(b-1)) + digits b (x-(b-1)) = x + digits b x + (b-1) := by
  let p := x / b^3
  let u := x % b^3
  let k := b-1-1-u
  have hpow : b ≤ b^3 := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 1 ≤ 3)
  have hp : 0 < b^3 := by omega
  have hlow : 1 ≤ p := (Nat.le_div_iff_mul_le hp).mpr (by rw [Nat.one_mul]; exact layer)
  have hhigh : p < b := by
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    rw [← Nat.pow_succ']
    exact hx
  have hu : u < b-1 := early
  have hupos : 0 ≤ u := Nat.zero_le _
  have hk : k < b := by unfold k; omega
  have split : x = p*b^3+u := by
    unfold p u
    rw [Nat.mul_comm, Nat.div_add_mod]
  have heq : (p-1)*b^3 + b^3 = p*b^3 := by
    rw [← Nat.succ_mul, show (p-1).succ = p by omega]
  have prev : x-(b-1) = (p-1)*b^3 + (b^3-1-k) := by unfold k; omega
  have hsum : digits b x = p+u := by
    rw [split, digits_prefix hb p 3 u (by omega), digits_small hb p hhigh,
        digits_small hb u (by omega)]
  have hcomp := digits_complement hb 3 k (by omega)
  rw [digits_small hb k hk] at hcomp
  refine ⟨by omega, ?_⟩
  have loss : digits b (x-(b-1)) = p-1 + digits b (b^3-1-k) := by
    rw [prev, digits_prefix hb (p-1) 3 _ (by omega), digits_small hb _ (by omega)]
  have hku : k+u = b-1-1 := by unfold k; omega
  omega

/-- Four-digit progression maximum in constant time, with the single
correction from SuffixEntrance (3). -/
def progressionMax (b x : Nat) :=
  x + digits b x + (if b^3 ≤ x ∧ x % b^3 < b-1 then b-1 else 0)

theorem progression_le (hb : 11 ≤ b) (hx : x < b^4) (hy : y ≤ x)
    (hm : y%(b-1) = x%(b-1)) : y + digits b y ≤ progressionMax b x := by
  have hb2 : 2 ≤ b := by omega
  by_cases better : x + digits b x < y + digits b y
  · obtain ⟨gap, layer, early⟩ := four_location hb2 hx hy hm better
    have val := (borrow_value hb2 hx layer early).2
    rw [show x-(b-1) = y by omega] at val
    rw [progressionMax, if_pos ⟨layer, early⟩, val]
    exact Nat.le_refl _
  · exact Nat.le_trans (Nat.le_of_not_gt better) (Nat.le_add_right _ _)

theorem progression_attained (hb : 11 ≤ b) (hx : x < b^4) :
    ∃ y ≤ x, y%(b-1) = x%(b-1) ∧ y + digits b y = progressionMax b x := by
  unfold progressionMax
  split
  · next h =>
    obtain ⟨le, val⟩ := borrow_value (by omega) hx h.1 h.2
    exact ⟨x-(b-1), Nat.sub_le _ _, prev_mod le (Nat.dvd_refl _), val⟩
  · exact ⟨x, Nat.le_refl _, rfl, rfl⟩

/-- With a fifth digit, the maximum is still attained among the last
three progression points. A missing predecessor contributes zero. -/
def progressionMax5 (b x : Nat) :=
  let u := x - (b-1)
  let v := x - 2*(b-1)
  max (max (x + digits b x) (u + digits b u)) (v + digits b v)

theorem progression_le5 (hb : 11 ≤ b) (hx : x < b^5) (hy : y ≤ x)
    (hm : y%(b-1) = x%(b-1)) : y + digits b y ≤ progressionMax5 b x := by
  have hb2 : 2 ≤ b := by omega
  unfold progressionMax5
  by_cases le : y + digits b y ≤ x + digits b x
  · exact Nat.le_trans le (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
  have lt : y < x := by
    by_cases he : y = x
    · rw [he] at le
      exact False.elim (le (Nat.le_refl _))
    omega
  have gain := improved hb2 hm (Nat.lt_of_not_ge le)
  have loss := digit_loss_lt (k := 4) hb2 lt hx
  have h1 := positive_gap lt hm
  by_cases one : y + (b-1) = x
  · rw [show x-(b-1) = y by omega]
    exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  have two : (y+(b-1))%(b-1) = x%(b-1) := by rw [Nat.add_mod_right, hm]
  have h2 := positive_gap (by omega : y+(b-1) < x) two
  have he : y + (b-1) + (b-1) = x := by
    by_cases strict : y + (b-1) + (b-1) < x
    · have h3 := positive_gap strict (by rw [Nat.add_mod_right, two] : _ % (b-1) = x%(b-1))
      omega
    omega
  rw [show x-2*(b-1) = y by omega]
  exact Nat.le_max_right _ _

private theorem extend_witness {m : Nat}
    (old : ∃ y ≤ x, y%(b-1) = x%(b-1) ∧ y + digits b y = m)
    (hd : b-1 ∣ k) :
    ∃ y ≤ x, y%(b-1) = x%(b-1) ∧
      y + digits b y = max m (x-k + digits b (x-k)) := by
  by_cases small : x-k + digits b (x-k) ≤ m
  · rw [Nat.max_eq_left small]
    exact old
  have le : k ≤ x := by
    by_cases lt : x < k
    · rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt lt), digits_zero] at small
      omega
    omega
  exact ⟨x-k, Nat.sub_le _ _, prev_mod le hd, (Nat.max_eq_right (by omega)).symm⟩

theorem progression_attained5 (b x : Nat) :
    ∃ y ≤ x, y%(b-1) = x%(b-1) ∧ y + digits b y = progressionMax5 b x := by
  have init : ∃ y ≤ x, y%(b-1) = x%(b-1) ∧ y + digits b y = x + digits b x :=
    ⟨x, Nat.le_refl _, rfl, rfl⟩
  exact extend_witness (extend_witness init (Nat.dvd_refl _)) (Nat.dvd_mul_left _ 2)

theorem progression_agree (hb : 11 ≤ b) (hx : x < b^4) :
    progressionMax5 b x = progressionMax b x := by
  have hx' := Nat.lt_of_lt_of_le hx
    (Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 4 ≤ 5))
  apply Nat.le_antisymm
  · obtain ⟨y, le, hm, eq⟩ := progression_attained5 b x
    rw [← eq]
    exact progression_le hb hx le hm
  · obtain ⟨y, le, hm, eq⟩ := progression_attained hb hx
    rw [← eq]
    exact progression_le5 hb hx' le hm

end Classification.General.PeakWord

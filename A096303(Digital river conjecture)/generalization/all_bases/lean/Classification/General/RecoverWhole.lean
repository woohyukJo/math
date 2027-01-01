import Classification.General.RecoverEval
import Classification.General.RecoverProcess

/-! A constant-size unrestricted maximum. Among lower complete
two-digit blocks only the last one can matter since the digit sum
of any six-digit number is at most 6D. -/
namespace Classification.General.RecoverEval

open PeakWord

variable {b u z x y : Nat} {tag v : Int} {focus : Bool}

theorem pair_bound (hb : 2 ≤ b) (small : u < b*b) (le : z ≤ u) :
    z + digits b z ≤ pair b u := by
  have pos : 0 < b := by omega
  have up := (Nat.div_lt_iff_lt_mul pos).mpr small
  have low := (Nat.div_lt_iff_lt_mul pos).mpr (by omega : z < b*b)
  have now := Nat.div_add_mod u b
  have prev := Nat.div_add_mod z b
  have high := Nat.mod_lt u pos
  have floor := Nat.mod_lt z pos
  rw [digits_eq hb z,digits_small hb _ low]
  simp only [pair]
  by_cases same : z/b = u/b
  · rw [same] at prev ⊢
    split <;> omega
  have lower : z/b < u/b := by
    apply Nat.lt_of_not_ge
    intro bad
    have step := Nat.mul_le_mul_left b (by omega : u/b+1 ≤ z/b)
    rw [Nat.mul_succ] at step
    omega
  rw [if_neg (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) lower))]
  have step := Nat.mul_le_mul_left b lower
  rw [Nat.mul_succ] at step
  rw [Nat.mul_comm (u/b) b]
  omega

theorem whole_bound (hb : 11 ≤ b) (small : x < b^6) (le : y ≤ x) :
    y + digits b y ≤ whole b x := by
  have base : 2 ≤ b := by omega
  let B := b*b
  let q := x/B
  let u := x%B
  have pos : 0 < B := Nat.mul_pos (by omega) (by omega)
  have room : 6*(b-1) ≤ B := by
    have := Nat.mul_le_mul_right b hb
    unfold B
    omega
  have align : q*B+u=x := by unfold q u; rw [Nat.mul_comm,Nat.div_add_mod]
  have rem : u < B := Nat.mod_lt _ pos
  have cap : q < b^4 := by
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    rw [show B=b^2 from (Nat.pow_two b).symm,← Nat.pow_add]
    exact small
  let now := q*B+sum4 b q+pair b u
  let prior := q*B-1+sum4 b (q-1)+2*(b-1)
  change _ ≤ if q = 0 || 6*(b-1) ≤ u then now else max now prior
  have main : now ≤ if q = 0 || 6*(b-1) ≤ u then now else max now prior := by
    split
    · exact Nat.le_refl _
    exact Nat.le_max_left _ _
  by_cases here : q*B ≤ y
  · have eq := digits_prefix base q 2 (y-q*B) (by rw [Nat.pow_two]; change y-q*B < B; omega)
    rw [Nat.pow_two,show b*b=B from rfl,Nat.add_sub_of_le here] at eq
    have bound := pair_bound base rem (by omega : y-q*B ≤ u)
    apply Nat.le_trans _ main
    unfold now
    rw [sum4_eq base cap]
    omega
  have one : 1 ≤ q := by
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero,Nat.zero_mul] at here
    omega
  have prev : (q-1)*B+B=q*B := by
    rw [← Nat.succ_mul,show (q-1).succ=q by omega]
  have free : x ≤ now := by
    have self := pair_bound base rem (Nat.le_refl _)
    unfold now
    omega
  have cheap := digits_power_bound base (by omega : y < b^6)
  by_cases far : y+6*(b-1) ≤ x
  · exact Nat.le_trans (by omega : y+digits b y ≤ now) main
  have large : (q-1)*B ≤ y := by omega
  have len : y-(q-1)*B < b^2 := by rw [Nat.pow_two]; change _ < B; omega
  have eq := digits_prefix base (q-1) 2 _ len
  rw [Nat.pow_two,show b*b=B from rfl,Nat.add_sub_of_le large] at eq
  have := digits_power_bound base len
  have h : y+digits b y ≤ prior := by
    unfold prior
    rw [sum4_eq base (by omega : q-1 < b^4)]
    omega
  rw [if_neg (by simp only [Bool.or_eq_true,decide_eq_true_eq]; omega)]
  exact Nat.le_trans h (Nat.le_max_right _ _)

end Classification.General.RecoverEval

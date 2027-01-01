import Classification.General.HighCarry

/-! A reverse pivot costing at most two thirds of a digit, up to an
additive two. When the leading digit is one, the half-step grid
avoids rounding a number barely above b^p all the way up to 2b^p. -/
namespace Classification.General.PreHigh

open Reverse

variable {b a H k : Nat}

theorem rounded (hb : 128 ≤ b) (high : b ≤ H) :
    ∃ p Y : Nat, b^p ≤ H ∧ H ≤ Y ∧ 20*Y ≤ 31*H ∧ Y ≤ b^(p+1) ∧
      3*digits b Y ≤ 2*b+6 := by
  have base : 2 ≤ b := by omega
  have pos : 0 < b := by omega
  obtain ⟨p,hp,low,top⟩ := scaled_power_window base Nat.zero_lt_one
    (by simpa using high : 1*b^1 ≤ H)
  rw [Nat.one_mul] at low top
  let W := b^p
  have pw : 0 < W := Nat.pow_pos pos
  change W ≤ H at low
  have full : b*W = b^(p+1) := (Nat.pow_succ' (n:=p)).symm
  by_cases small : 2*H ≤ 3*W
  · let d := (b+1)/2
    let T := b^(p-1)
    have eq : b*T = W := by
      unfold T W
      rw [← Nat.pow_succ',show (p-1).succ=p by omega]
    have fit := Nat.mul_le_mul_right T (by unfold d; omega : 3*b ≤ 2*(b+d))
    have room := Nat.mul_le_mul_right T (by unfold d; omega : 20*(b+d) ≤ 31*b)
    rw [Nat.mul_assoc,Nat.mul_assoc 2,eq] at fit
    rw [Nat.mul_assoc,Nat.mul_assoc 31,eq] at room
    have height := Nat.mul_le_mul_right W (by omega : 2 ≤ b)
    rw [full] at height
    refine ⟨p,(b+d)*T,low,by omega,by omega,by omega,?_⟩
    have cost : digits b (b+d) = 1+d := by
      simpa only [Nat.mul_one,digits_small base 1 base] using digits_digit base 1 d (by unfold d; omega)
    unfold T
    rw [digits_shift base,cost]
    unfold d
    omega
  by_cases middle : H ≤ 2*W
  · refine ⟨p,2*W,low,middle,by omega,?_,?_⟩
    · rw [← full]
      exact Nat.mul_le_mul_right _ (by omega)
    unfold W
    rw [digits_shift base,digits_small base 2 (by omega)]
    omega
  let m := H/W
  have le : m*W ≤ H := Nat.div_mul_le_self _ _
  have up : H < (m+1)*W := (Nat.div_lt_iff_lt_mul pw).mp (Nat.lt_succ_self _)
  by_cases cheap : 3*(m+1) ≤ 2*b+6
  · refine ⟨p,(m+1)*W,low,Nat.le_of_lt up,?_,?_,?_⟩
    · rw [Nat.succ_mul m]; omega
    · rw [← full]
      exact Nat.mul_le_mul_right _ (by omega)
    unfold W
    rwa [digits_shift base,digits_small base _ (by omega : m+1 < b)]
  have fit := Nat.mul_le_mul_right W (by omega : 20*b ≤ 31*m)
  rw [Nat.mul_assoc,Nat.mul_assoc 31,full] at fit
  refine ⟨p,b^(p+1),low,Nat.le_of_lt top,by omega,Nat.le_refl _,?_⟩
  have one := digits_shift base 1 (p+1)
  rw [Nat.one_mul,digits_small base 1 (by omega)] at one
  omega

/-- A small ceiling sufficient for every excess of at most four
digits of initial cost. The competing extreme lies in the row
immediately preceding the last row. -/
theorem ceiling4 (hb : 128 ≤ b) : Ceiling b (4*b+b/2) (b/2+4) := by
  intro x hx
  have base : 2 ≤ b := by omega
  have q := (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr (by omega : x < 5*b)
  have split := Nat.div_add_mod x b
  have rem := Nat.mod_lt x (by omega : 0 < b)
  rw [digits_eq base,digits_small base _ (by omega)]
  by_cases last : x/b=4
  · rw [last,Nat.mul_comm b 4] at split
    omega
  have prev := Nat.mul_le_mul_left b (by omega : x/b ≤ 3)
  rw [Nat.mul_comm b 3] at prev
  omega

end Classification.General.PreHigh

import Classification.Seven.Rows.Defs

namespace Classification.Seven.Rows

private theorem prefixCost {m t : Nat} (lo : 7^m<t) (hi : t<7*7^m) : 2≤R.s t := by
  have div : t/7^m<7 := (Nat.div_lt_iff_lt_mul (R.pow_pos m)).mpr hi
  have split : R.s t=R.s (t/7^m)+R.s (t%7^m) := R.splitDigit t m
  rw [R.small _ div] at split
  have low : 1≤t/7^m := (Nat.le_div_iff_mul_le (show 0<7^m from R.pow_pos m)).mpr
    (by rw [Nat.one_mul];omega)
  by_cases high : 2≤t/7^m
  · omega
  have eq := Nat.div_add_mod t (7^m)
  rw [show t/7^m=1 by omega,Nat.mul_one] at eq
  have := R.s_pos (t%7^m) (by omega)
  omega

/-- The initial half-block gap keeps the trajectory below the pivot
    until every remaining clock prefix has digit sum at least two. -/
theorem gap {h i x y : Nat} (hh : 10000≤h) (time : 7^(h-3)≤i)
    (hi : i≤7^(h-2)) (small : 2*x≤7^(h-3)) (tag : Tagged 1 0 i x)
    (p : Track 1 0 i x (7^(h-2)) y) : y≤7^(h-3)+7^(h-19) := by
  rcases Nat.eq_or_lt_of_le hi with endAt|active
  · rw [p.same endAt.symm]
    exact Nat.le_trans (by omega : x≤7^(h-3)) (Nat.le_add_right _ _)
  let r := h/10
  let L := 2*height r+1
  let q := 7^(h-3-L)+1
  have fit := heightFit r
  have hr : 2≤r ∧ h<10*(r+1) ∧ 10*r≤h := by unfold r;omega
  have len : 1≤L ∧ r+L≤h-3 := by unfold L;omega
  have grow : 300*r+600<7^r := Reverse.growth R _ (by omega)
  have size : 0<7^(h-3-L) := R.pow_pos _
  have wide : 7^(h-2-L)=7*7^(h-3-L) := by
    rw [← Nat.pow_succ',show (h-3-L).succ=h-2-L by omega]
  have cut : q*7^L=7^(h-3)+7^L := by
    unfold q
    rw [Nat.succ_mul,← Nat.pow_add,Nat.sub_add_cancel (by omega)]
  have cost := Nat.mul_lt_mul_of_pos_right
    (by omega : 2*(6*(h-3)+1)<7^r) (by exact R.pow_pos _ : 0<7^L)
  rw [← Nat.pow_add,Nat.mul_assoc 2] at cost
  have room : 2*((6*(h-3)+1)*7^L)<7^(h-3) :=
    Nat.lt_of_lt_of_le cost (R.pow_mono len.2)
  have tail := suffix (c:=1) (d:=0) (B:=7^(h-3)) (q:=q) len.1
    (by omega : L≤h-2) (by unfold q;omega)
    (by intro z below;have : R.s z≤6*(h-3) := R.lowDigits _ _ below;omega)
    (by
      intro t lo hi
      rw [wide] at hi
      have := prefixCost lo hi
      rw [show R.s (7^(h-3))=1 from R.powSum _];omega)
    (longFloor hr.1 (Nat.le_refl _))
  have bound : y≤7^(h-3)+2*7^(height r) := by
    apply peak (by omega) (Nat.le_refl _) tag p _ tail
    intro t z path early
    have : 0<7^L := R.pow_pos _
    have budget := Nat.mul_le_mul_left (6*(h-3)+1) (by omega : t-i≤7^L)
    exact Nat.le_of_lt (waitBelow (by omega) path)
  have : 2*7^(height r)<7^(h-19) := R.double (by omega : height r<h-19)
  omega

end Classification.Seven.Rows

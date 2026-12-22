import Classification.Six.Sort.Carry

namespace Classification.Six.Sort

/-- Below 36 the last two digits are independent of the prefix. -/
private theorem pairDigits (w : Nat) {t : Nat} (lt : t<36) :
    R.s (36*w+t)=R.s w+dig t := by
  rw [Nat.mul_comm 36,← digEq _ (by omega)]
  exact R.prefixSum w 2 t lt

/-- The outer carry inserts exactly 6^(h-1)-1 terminal digits equal to five. -/
theorem place {e h n : Nat} (hh : 96≤h) (big : e+n+100≤h) :
    ∃ V N, 3≤V ∧ n<(6*V-2)*6^(h+h) ∧
      (∀ x<(6*V-2)*6^(h+h), R.s x+e≤6^(h+h)) ∧
      e+R.s (6*V-2)=6^h-5*h+1 ∧ e+R.s (6*V-1)=Front.drift (h-1) ∧
      e+R.s V=ordinary h ∧
      (∀ i<18, e+R.s (6*V+i)+1=ordinary h+1+R.s i) ∧
      (6*V+18)*6^(h+h)=N*6^(6^(h-1)+1+(h+h)) ∧
      e+R.s N=6^(h-1)-5*(h-1)-4 := by
  let P := 6^(h-1)
  let τ := P-1
  let d := P-5*(h-1)-4
  let r := d-e-1
  let N := R.ones (r+1)
  let W := N*6^τ-1
  let V := 6*W+3
  have grow : 300*(h-1)+600<P := Reverse.growth R _ (by omega)
  have scale : 6^h=6*P := by
    unfold P
    rw [← Nat.pow_succ',show (h-1).succ=h by omega]
  have tv : 0<τ := by unfold τ;omega
  have dr : e+r+1=d := by unfold r d;omega
  obtain ⟨weight,sm,lo⟩ := R.onesSpec (r+1)
  have nb : 0<N := by unfold N;omega
  have ne : 0<N*6^τ := Nat.mul_pos nb (R.pow_pos _)
  have last : 6*V+18=N*6^(P+1) := by
    rw [show P+1=τ+2 by unfold τ;omega,Nat.pow_add,← Nat.mul_assoc]
    unfold V W
    omega
  have full : (6*V+18)*6^(h+h)=N*6^(P+1+(h+h)) := by
    rw [last,Nat.pow_add 6 (P+1),Nat.mul_assoc]
  have wb : R.s W=r+5*τ := Gate.before R r τ 0 tv (by decide)
  have base : e+R.s W+3=ordinary h := by
    unfold d at dr
    unfold ordinary
    unfold τ at wb
    omega
  have side : 3≤V := by unfold V;omega
  have size : 300*h+600<6^h := Reverse.growth R _ (by omega)
  refine ⟨V,N,side,?_,?_,?_,?_,?_,?_,full,?_⟩
  · have : h+h<6^(h+h) := R.grows _
    have := Nat.le_mul_of_pos_left (6^(h+h)) (by omega : 0<6*V-2)
    omega
  · intro x hx
    have endBound := Nat.mul_le_mul_right (6^(h+h)) (by omega : 6*V-2≤6*V+18)
    rw [full] at endBound
    have w : N≤6^(r+1) := Nat.le_of_lt sm
    have upper := Nat.mul_le_mul_right (6^(P+1+(h+h))) w
    rw [← Nat.pow_add] at upper
    have digits : R.s x≤5*(r+1+(P+1+(h+h))) :=
      R.lowDigits _ _ (Nat.lt_of_lt_of_le hx (Nat.le_trans endBound upper))
    have sq := Nat.mul_le_mul_right (6^h) (by omega : 12≤6^h)
    rw [Nat.pow_add]
    unfold d at dr
    omega
  · rw [show 6*V-2=36*W+16 by unfold V;omega,pairDigits W (by decide),
      show dig 16=6 by decide]
    unfold ordinary at base;omega
  · rw [show 6*V-1=36*W+17 by unfold V;omega,pairDigits W (by decide),
      show dig 17=7 by decide,Front.drift,Nat.sub_add_cancel (by omega : 1≤h)]
    unfold ordinary at base;omega
  · have v : R.s V=R.s W+3 := R.digit W 3 (by decide)
    rw [v,← Nat.add_assoc,base]
  · intro i hi
    have digit : dig (18+i)=3+dig i := by unfold dig;omega
    rw [show 6*V+i=36*W+(18+i) by unfold V;omega,pairDigits W (by omega),digit,
      digEq i (by omega)]
    omega
  · rw [show R.s N=r+1 from weight,← Nat.add_assoc]
    exact dr

end Classification.Six.Sort

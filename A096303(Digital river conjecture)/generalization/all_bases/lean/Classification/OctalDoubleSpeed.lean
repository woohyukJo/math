import Classification.OctalSpeed

namespace Classification.Octal.Speed
open Ascend

variable {k m C c i x : Nat}

/-- At a doubled target the last interior aligned boundary can have
    order k itself. Its order still cannot exceed k. -/
theorem remainingTwice (top : C<2*8^k) (pos : 0<C) (align : 8^m ∣ C) :
    C+8^m≤2*8^k := by
  have size := Nat.le_of_dvd pos align
  have le : m≤k := by
    by_cases lt : k<m
    · have : 2*8^k<8^m := O.double lt;omega
    omega
  have dvd := Nat.dvd_sub (Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 8 le) 2) align
  have := Nat.le_of_dvd (by omega : 0<2*8^k-C) dvd
  omega

theorem advanceTwice (hc : 8≤c) (track : 8*i≤x) (small : x<8*(2*8^k)) :
    ∃ t y, i<t ∧ t≤2*8^k ∧ 8*t≤y ∧ Path c i x t y := by
  by_cases same : i/64=x/8/64
  · obtain ⟨v,high,eq⟩ := close hc track same
    exact ⟨i+1,v,by omega,by omega,high,.step eq (.refl _ _)⟩
  let N := 64*(i/64+1)
  obtain ⟨m,order,B,j,div,drop,eq,lt,high,dig⟩ :=
    chooseBoundary (i:=i) (C:=N) (x:=x/8) (Nat.dvd_mul_right _ _) (by unfold N;omega) (by unfold N;omega)
  have big : 0<B := by omega
  have stop := remainingTwice (by omega : B<2*8^k) big div
  have g : O.s x=O.s (x/8)+x%8 := O.s_div _
  obtain ⟨t,y,prog,lim,tiny,up,p⟩ := returnPair (eightPair hc order div big drop)
    eq lt (by omega : 8*B≤x) (by omega)
  by_cases front : 8*t≤y
  · have : 64≤8^m := O.pow_mono order
    exact ⟨t,y,prog,by omega,front,p⟩
  have t0 : B+(t-B)=t := by omega
  have y0 : 8*B+(y-8*B)=y := by omega
  have recov : ∃ j z, j≤B+8^m ∧ 8*j≤z ∧ Path c t y j z := by
    by_cases short : m=2
    · subst m
      obtain ⟨j,z,h,r,a⟩ := catchShort hc div (by omega : t-B≤1) (y-8*B)
      rw [t0,y0] at a
      exact ⟨j,z,by omega,r,a⟩
    have room : 512≤8^m := O.pow_mono (by omega : 3≤m)
    obtain ⟨j,z,h,r,a⟩ := catchLine hc div (by omega) (by omega : t-B≤9) (y-8*B)
    rw [t0,y0] at a
    exact ⟨j,z,by omega,r,a⟩
  obtain ⟨j,z,h,r,a⟩ := recov
  have := a.order
  exact ⟨j,z,by omega,by omega,r,p.trans a⟩

theorem onLineTwice {i x : Nat} (hc : 8≤c) (time : i≤2*8^k) (track : 8*i≤x) :
    ∃ j y, j≤2*8^k ∧ 8*(2*8^k)≤y ∧ Path c i x j y := by
  by_cases top : 8*(2*8^k)≤x
  · exact ⟨i,x,time,top,.refl _ _⟩
  obtain ⟨t,v,prog,lim,ok,p⟩ := advanceTwice hc track (by omega : x<8*(2*8^k))
  obtain ⟨j,y,b,h,q⟩ := onLineTwice hc lim ok
  exact ⟨j,y,b,h,p.trans q⟩
termination_by 2*8^k-i
decreasing_by omega

theorem twice (hc : 8≤c) (hk : 3≤k) (hi : i≤9) (x : Nat) :
    ∃ j y, j≤2*8^k ∧ 8*(2*8^k)≤y ∧ Path c i x j y := by
  have big : 512≤8^k := O.pow_mono hk
  obtain ⟨t,v,lim,ok,p⟩ := catchLine (C:=0) hc (Nat.dvd_zero (8^k)) (by omega) hi x
  rw [Nat.mul_zero,Nat.zero_add,Nat.zero_add] at p
  obtain ⟨j,y,b,h,q⟩ := onLineTwice hc (by omega : t≤2*8^k) ok
  exact ⟨j,y,b,h,p.trans q⟩

end Classification.Octal.Speed

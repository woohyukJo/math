import Classification.OctalCatch
namespace Classification.Octal.Speed
open Ascend

variable {c k i x m C j : Nat}

theorem octShift (C : Nat) : O.s (8*C)=O.s C := by
  have e : O.s (8*C+0)=O.s C+0 := O.digit _ _ O.pos
  simpa only [Nat.add_zero] using e

theorem eightPair (hc : 8≤c) (order : 2≤m) (align : 8^m ∣ C)
    (pos : 0<C) (drop : O.s (C-1)+1=O.s C+7*m) : Pair m c C (8*C) := by
  have g : O.s (8*C-1)=O.s (C-1)+7 := by
    rw [show 8*C-1=8*(C-1)+7 by omega]
    exact O.digit _ _ (by decide)
  exact ⟨order,align,Nat.dvd_mul_left_of_dvd align 8,by omega,by omega,by omega,
    by intro;omega⟩

/-- No carry past the shared 64-block. The only close case is a
    single increment in the quotient, costing at most six digit units. -/
theorem close (hc : 8≤c) (track : 8*i≤x) (same : i/64=x/8/64) :
    ∃ y, 8*(i+1)≤y ∧ y+O.s i=x+O.s x+c := by
  have g : O.s x=O.s (x/8)+x%8 := O.s_div x
  have e (v : Nat) : O.s v=O.s (v/64)+((v%64)%8+(v%64)/8) := by
    have t : O.s v=O.s (v/64)+O.s (v%64) := O.splitDigit v 2
    rw [t,digit (x:=v%64) (by omega),sum]
  have a := e i
  rw [same] at a
  have b := e (x/8)
  suffices h : 8*(i+1)+O.s i≤x+O.s x+c by
    exact ⟨x+O.s x+c-O.s i,by omega,by omega⟩
  by_cases eq : i=x/8
  · rw [eq];omega
  by_cases one : i+1=x/8
  · have rel : x/8%64=i%64+1 := by omega
    rw [rel] at b
    omega
  omega

theorem remaining (top : C<8^k) (pos : 0<C) (align : 8^m ∣ C) :
    C+8^m≤8^k := by
  have size := Nat.le_of_dvd pos align
  have lt : m<k := by
    by_cases le : k≤m
    · have : 8^k≤8^m := O.pow_mono le;omega
    omega
  have dvd := Nat.dvd_sub (Nat.pow_dvd_pow 8 (Nat.le_of_lt lt)) align
  have := Nat.le_of_dvd (by omega : 0<8^k-C) dvd
  omega

theorem advance (hc : 8≤c) (track : 8*i≤x) (small : x<8*8^k) :
    ∃ t y, i<t ∧ t≤8^k ∧ 8*t≤y ∧ Path c i x t y := by
  by_cases same : i/64=x/8/64
  · obtain ⟨v,high,eq⟩ := close hc track same
    exact ⟨i+1,v,by omega,by omega,high,.step eq (.refl _ _)⟩
  let N := 64*(i/64+1)
  obtain ⟨m,order,B,j,div,drop,eq,lt,high,dig⟩ :=
    chooseBoundary (i:=i) (C:=N) (x:=x/8) (Nat.dvd_mul_right _ _) (by unfold N;omega) (by unfold N;omega)
  have big : 0<B := by omega
  have stop := remaining (by omega : B<8^k) big div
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

theorem onLine {i x : Nat} (hc : 8≤c) (time : i≤8^k) (track : 8*i≤x) :
    ∃ j y, j≤8^k ∧ 8*8^k≤y ∧ Path c i x j y := by
  by_cases top : 8*8^k≤x
  · exact ⟨i,x,time,top,.refl _ _⟩
  obtain ⟨t,v,prog,lim,ok,p⟩ := advance hc track (by omega : x<8*8^k)
  obtain ⟨j,y,b,h,q⟩ := onLine hc lim ok
  exact ⟨j,y,b,h,p.trans q⟩
termination_by 8^k-i
decreasing_by omega

theorem speedEight (hc : 8≤c) (hk : 3≤k) (hi : i≤9) (x : Nat) :
    ∃ j y, j≤8^k ∧ 8*8^k≤y ∧ Path c i x j y := by
  have big : 512≤8^k := O.pow_mono hk
  obtain ⟨t,v,lim,ok,p⟩ := catchLine (C:=0) hc (Nat.dvd_zero (8^k)) (by omega) hi x
  rw [Nat.mul_zero,Nat.zero_add,Nat.zero_add] at p
  obtain ⟨j,y,b,h,q⟩ := onLine hc (by omega : t≤8^k) ok
  exact ⟨j,y,b,h,p.trans q⟩

end Classification.Octal.Speed

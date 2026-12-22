import Classification.Decimal.Gate.Pair
namespace Classification.Decimal.Speed
open Ascend

variable {c T i x m C j : Nat}

theorem tenShift (C : Nat) : D.s (10*C)=D.s C := by
  have e : D.s (10*C+0)=D.s C+0 := D.digit _ _ D.pos
  simpa only [Nat.add_zero] using e

theorem tenPair (hc : 10≤c) (order : 2≤m) (align : 10^m ∣ C)
    (pos : 0<C) (drop : D.s (C-1)+1=D.s C+9*m) : Pair m c C (10*C) := by
  have g : D.s (10*C-1)=D.s (C-1)+9 := by
    rw [show 10*C-1=10*(C-1)+9 by omega]
    exact D.digit _ _ (by decide)
  exact ⟨order,align,Nat.dvd_mul_left_of_dvd align 10,by omega,by omega,by omega,
    by intro;omega⟩

/-- No carry past the shared 100-block. The only close case is a
    single increment in the quotient, costing at most eight digit units. -/
theorem close (hc : 10≤c) (track : 10*i≤x) (same : i/100=x/10/100) :
    ∃ y, 10*(i+1)≤y ∧ y+D.s i=x+D.s x+c := by
  have g : D.s x=D.s (x/10)+x%10 := D.s_div x
  have e (v : Nat) : D.s v=D.s (v/100)+((v%100)%10+(v%100)/10) := by
    have t : D.s v=D.s (v/100)+D.s (v%100) := D.splitDigit v 2
    rw [t,digit (x:=v%100) (by omega),sum]
  have a := e i
  rw [same] at a
  have b := e (x/10)
  suffices h : 10*(i+1)+D.s i≤x+D.s x+c by
    exact ⟨x+D.s x+c-D.s i,by omega,by omega⟩
  by_cases eq : i=x/10
  · rw [eq];omega
  by_cases one : i+1=x/10
  · have rel : x/10%100=i%100+1 := by omega
    rw [rel] at b
    omega
  omega

theorem advance (hc : 10≤c) (room : T=100 ∨ 1000 ∣ T) (track : 10*i≤x) (small : x<10*T) :
    ∃ t y, i<t ∧ t≤T ∧ 10*t≤y ∧ Path c i x t y := by
  by_cases same : i/100=x/10/100
  · obtain ⟨v,high,eq⟩ := close hc track same
    exact ⟨i+1,v,by omega,by omega,high,.step eq (.refl _ _)⟩
  let N := 100*(i/100+1)
  obtain ⟨m,order,B,j,div,drop,eq,lt,high,dig⟩ :=
    chooseBoundary (i:=i) (C:=N) (x:=x/10) (Nat.dvd_mul_right _ _) (by unfold N;omega) (by unfold N;omega)
  have big : 0<B := by omega
  have stop : B+100≤T ∧ (3≤m → B+1000≤T) := by
    have bt : B<T := by omega
    have mul : 100 ∣ B := Nat.dvd_trans (Nat.pow_dvd_pow 10 order) div
    have mulT : 100 ∣ T := by rcases room with e|d <;> omega
    refine ⟨by omega,?_⟩
    intro m3
    have : 1000 ∣ B := Nat.dvd_trans (Nat.pow_dvd_pow 10 m3) div
    rcases room with e|d <;> omega
  have g : D.s x=D.s (x/10)+x%10 := D.s_div _
  obtain ⟨t,y,prog,lim,tiny,up,p⟩ := returnPair (tenPair hc order div big drop)
    eq lt (by omega : 10*B≤x) (by omega)
  by_cases front : 10*t≤y
  · have : 100≤10^m := D.pow_mono order
    exact ⟨t,y,prog,by omega,front,p⟩
  have t0 : B+(t-B)=t := by omega
  have y0 : 10*B+(y-10*B)=y := by omega
  have recov : ∃ j z, j≤T ∧ 10*j≤z ∧ Path c t y j z := by
    by_cases short : m=2
    · subst m
      obtain ⟨j,z,h,r,a⟩ := catchShort hc div (by omega : t-B≤4) (y-10*B)
      rw [t0,y0] at a
      exact ⟨j,z,by omega,r,a⟩
    have bound := stop.2 (by omega)
    have wide : 1000≤10^m := D.pow_mono (by omega : 3≤m)
    obtain ⟨j,z,h,r,a⟩ := catchLine hc div (by omega) (by omega : t-B≤11) (y-10*B)
    rw [t0,y0] at a
    exact ⟨j,z,by omega,r,a⟩
  obtain ⟨j,z,h,r,a⟩ := recov
  have := a.order
  exact ⟨j,z,by omega,by omega,r,p.trans a⟩

theorem onLine {i x : Nat} (hc : 10≤c) (room : T=100 ∨ 1000 ∣ T) (time : i≤T) (track : 10*i≤x) :
    ∃ j y, j≤T ∧ 10*T≤y ∧ Path c i x j y := by
  by_cases top : 10*T≤x
  · exact ⟨i,x,time,top,.refl _ _⟩
  obtain ⟨t,v,prog,lim,ok,p⟩ := advance hc room track (by omega : x<10*T)
  obtain ⟨j,y,b,h,q⟩ := onLine hc room lim ok
  exact ⟨j,y,b,h,p.trans q⟩
termination_by T-i
decreasing_by omega

theorem ten (hc : 10≤c) (align : 1000 ∣ T) (pos : 0<T) (hi : i≤11) (x : Nat) :
    ∃ j y, j≤T ∧ 10*T≤y ∧ Path c i x j y := by
  have big := Nat.le_of_dvd pos align
  obtain ⟨t,v,lim,ok,p⟩ := catchLine (C:=0) hc (Nat.dvd_zero (10^3)) (by decide) hi x
  rw [Nat.mul_zero,Nat.zero_add,Nat.zero_add] at p
  obtain ⟨j,y,b,h,q⟩ := onLine hc (.inr align) (by omega : t≤T) ok
  exact ⟨j,y,b,h,p.trans q⟩

theorem speedTen {k : Nat} (hc : 10≤c) (hk : 3≤k) (hi : i≤11) (x : Nat) :
    ∃ j y, j≤10^k ∧ 10*10^k≤y ∧ Path c i x j y :=
  ten hc (Nat.pow_dvd_pow 10 hk) (D.pow_pos _) hi x

theorem speed100 (hc : 10≤c) (hi : i≤4) (x : Nat) :
    ∃ j y, j≤100 ∧ 1000≤y ∧ Path c i x j y := by
  obtain ⟨t,v,lim,ok,p⟩ := catchShort (C:=0) hc (Nat.dvd_zero _) hi x
  rw [Nat.mul_zero,Nat.zero_add,Nat.zero_add] at p
  obtain ⟨j,y,b,h,q⟩ := onLine hc (.inl rfl) (by omega : t≤100) ok
  exact ⟨j,y,b,h,p.trans q⟩

end Classification.Decimal.Speed

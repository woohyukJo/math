import Classification.OctalFastCeiling
import Classification.OctalFastSmall

namespace Classification.Octal.Fast
open Ascend

theorem fastBand (m : Nat) (lo : 2≤m) :
    ∃ V, V<8^m ∧ O.Rev (-7) (7*m) V false ∧
      ∀ r≤V, ∀ z : Nat, z+(7*m+7)≤r+O.s r → z+O.s z+1<7*m+7 := by
  by_cases short : m≤73
  · obtain ⟨V,h,g,d⟩ := small m lo short
    exact ⟨V,h,g,fun r a z b => d r a z (Nat.zero_le _) b⟩
  obtain ⟨V,S,rev,room,digits,budget⟩ := fastControl m (by omega)
  refine ⟨V,room,rev,?_⟩
  intro r limit z step
  have := digits r limit
  have := digits z (by omega)
  omega

variable {m C V i j r : Nat}

private theorem belowDigits (align : 8^m ∣ C) (pos : 0<C)
    (drop : O.s (C-1)+1=O.s C+7*m) (hr : r<8^m) :
    O.s (8*C-1-r)+O.s r=O.s C+7*m+6 := by
  have g := leftDigits (Nat.dvd_mul_left_of_dvd align 8) (by omega) hr
  have e : O.s (8*C-1)=O.s (C-1)+7 := by
    rw [show 8*C-1=8*(C-1)+7 by omega]
    exact O.digit _ _ (by decide)
  omega

private theorem recover (order : 2≤m) (align : 8^m ∣ C) (pos : 0<C)
    (drop : O.s (C-1)+1=O.s C+7*m)
    (bound : r<8^m) (post : ∀ z : Nat, z+(7*m+7)≤r+O.s r → z+O.s z+1<7*m+7) :
    ∃ t y, C<t ∧ t≤C+2 ∧ 8*C≤y ∧ Path 4 C (8*C-1-r) t y := by
  have room := Nat.le_of_dvd pos align
  have dg := belowDigits align pos drop bound
  have := O.s_self r
  let y := 8*C-1-r+O.s (8*C-1-r)+4-O.s C
  have step : y+O.s C=8*C-1-r+O.s (8*C-1-r)+4 := by unfold y;omega
  by_cases done : 8*C≤y
  · exact ⟨C+1,y,by omega,by omega,done,.step step (.refl _ _)⟩
  let z := 8*C-1-y
  have lim := post z (by unfold z;omega)
  have g := belowDigits align pos drop (inside order lim)
  rw [show 8*C-1-z=y by unfold z;omega] at g
  have big : 64≤8^m := O.pow_mono order
  have cost := Speed.prefixDigits align (by omega : 1<8^m)
  rw [show O.s 1=1 from O.small 1 O.nontriv] at cost
  let w := y+O.s y+4-O.s (C+1)
  have high : 8*C≤w := by unfold z at *;unfold w;omega
  have eq : w+O.s (C+1)=y+O.s y+4 := by unfold w;omega
  exact ⟨C+2,w,by omega,by omega,high,.step step (.step eq (.refl _ _))⟩

/-- Below 8C the actual deficit before C has coefficient -11,
    so the -7 barrier controls every update. -/
private theorem follow {f : Nat → Nat}
    (order : 2≤m) (align : 8^m ∣ C) (pos : 0<C)
    (drop : O.s (C-1)+1=O.s C+7*m) (room : V<8^m)
    (upper : ∀ n, f n≤V)
    (stay : ∀ n, ∀ z≤f (n+1), z+O.s z≤f n+7+O.s n)
    (post : ∀ u≤V, ∀ z : Nat, z+(7*m+7)≤u+O.s u → z+O.s z+1<7*m+7)
    (time : i+j=C) (lim : j≤8^m) (bound : r≤f j) :
    ∃ t y, i<t ∧ t≤C+2 ∧ 8*C≤y ∧ Path 4 i (8*C-1-r) t y := by
  have size := Nat.le_of_dvd pos align
  induction j generalizing r i with
  | zero =>
    rw [Nat.add_zero] at time
    subst i
    have le := Nat.le_trans bound (upper 0)
    exact recover order align pos drop (by omega) (post r le)
  | succ j ih =>
    have := upper j
    have := upper (j+1)
    have := stay j r bound
    have digits := belowDigits align pos drop (by omega : r<8^m)
    have clock := leftDigits align pos lim
    rw [show C-1-j=i by omega] at clock
    let y := 8*C-1-r+O.s (8*C-1-r)+4-O.s i
    have step : y+O.s i=8*C-1-r+O.s (8*C-1-r)+4 := by unfold y;omega
    by_cases done : 8*C≤y
    · exact ⟨i+1,y,by omega,by omega,done,.step step (.refl _ _)⟩
    obtain ⟨t,w,prog,stop,high,path⟩ :=
      ih (i:=i+1) (r:=8*C-1-y) (by omega) (by omega) (by omega)
    rw [show 8*C-1-(8*C-1-y)=y by omega] at path
    exact ⟨t,w,by omega,stop,high,.step step path⟩

/-- The first deficit already lies below the floor at its
    actual clock. Later reverse updates use the whole ceiling. -/
theorem waitEight {m C i j x : Nat} (order : 2≤m) (align : 8^m ∣ C)
    (drop : O.s (C-1)+1=O.s C+7*m) (time : i+1+j=C) (small : j<8^m)
    (high : 8*C≤x) (digitBound : O.s C≤O.s x) :
    ∃ t y, i<t ∧ t≤C+2 ∧ 8*C≤y ∧ Path 4 i x t y := by
  obtain ⟨V,room,rev,post⟩ := fastBand m order
  obtain ⟨f,g⟩ := rev (-7) (by decide)
  have upper (n : Nat) := (g n).2.1
  have stay (n : Nat) (z : Nat) (hz : z≤f (n+1)) : z+O.s z≤f n+7+O.s n := by
    have := (g n).2.2 z hz (by intro h;cases h)
    unfold ZeroCycle.Short.Radix.F at this
    omega
  have pos : 0<C := by omega
  have := Nat.le_of_dvd pos align
  have := (g j).1
  have := upper j
  have clock := leftDigits align pos small
  rw [show C-1-j=i by omega] at clock
  let y := x+O.s x+4-O.s i
  have step : y+O.s i=x+O.s x+4 := by unfold y;omega
  by_cases done : 8*C≤y
  · exact ⟨i+1,y,by omega,by omega,done,.step step (.refl _ _)⟩
  obtain ⟨t,w,prog,stop,top,path⟩ :=
    follow order align pos drop room upper stay post time (Nat.le_of_lt small)
      (r:=8*C-1-y) (by omega)
  rw [show 8*C-1-(8*C-1-y)=y by omega] at path
  exact ⟨t,w,by omega,stop,top,.step step path⟩

end Classification.Octal.Fast

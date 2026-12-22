import Classification.OctalFastWait

namespace Classification.Octal.Early
open Ascend

variable {m p q i j x r V : Nat}

private def Match (p q : Nat) :=
  p=3 ∧ q=8 ∨ p=9 ∧ q=16 ∨ p=12 ∧ q=24 ∨ p=1 ∧ q=8 ∨ p=4 ∧ q=16 ∨ p=2 ∧ q=64 ∨ p=3 ∧ q=16 ∨ p=2 ∧ q=8

private theorem digits (pair : Match p q) :
    1≤p ∧ 1≤q ∧ O.s (p-1)≤4 ∧ O.s (p-1)+7≤O.s (q-1)+3 ∧
    O.s p+7≤O.s (q-1)+3 := by
  have lp : p≤12 := by unfold Match at pair;omega
  have lq : q≤64 := by unfold Match at pair;omega
  rw [digit (by omega : p-1<64),digit (by omega : q-1<64),digit (by omega : p<64)]
  unfold sum
  unfold Match at pair
  omega

/-- Below the position boundary the low m digits complement exactly. -/
private theorem below (hq : 1≤q) (hr : r<8^m) :
    O.s (q*8^m-1-r)+O.s r=O.s (q-1)+7*m := by
  have e : q*8^m=(q-1)*8^m+8^m := by
    rw [← Nat.succ_mul,show (q-1).succ=q by omega]
  have split : O.s ((q-1)*8^m+(8^m-1-r))=O.s (q-1)+O.s (8^m-1-r) :=
    O.prefixSum _ m _ (by change _<8^m;omega)
  have g : O.s (8^m-1-r)+O.s r=7*m := O.complement m r hr
  rw [show q*8^m-1-r=(q-1)*8^m+(8^m-1-r) by omega,split,Nat.add_assoc,g]

/-- Restricting the initial clock to its current group of eight words
    prevents a borrow out of the units digit of the prefix p-1. -/
private theorem backwards (pair : Match p q) (time : i+1+j=p*8^m)
    (since : p/8*8*8^m≤i) : O.s i+O.s j=O.s (p-1)+7*m := by
  let R := 8^m
  let t := i/R
  let u := i%R
  have pos : 0<R := O.pow_pos _
  have low : p/8*8≤t := (Nat.le_div_iff_mul_le pos).mpr since
  have high : t<p := (Nat.div_lt_iff_lt_mul pos).mpr (by change i<p*8^m;omega)
  have bound : p≤12 := by unfold Match at pair;omega
  have z : p-1-t<8 := by omega
  have prefixEq : O.s t+O.s (p-1-t)=O.s (p-1) := by
    rw [O.small (p-1-t) z,digit (by omega : t<64),digit (by omega : p-1<64)]
    unfold sum
    unfold Match at pair
    omega
  have len : u<R := Nat.mod_lt _ pos
  have diag : i=t*R+u := by unfold t u;rw [Nat.mul_comm,Nat.div_add_mod]
  have clock : i+1+j=p*R := time
  have e : j=(p-1-t)*R+(R-1-u) := by
    have g := Nat.mul_le_mul_right R high
    rw [Nat.succ_mul t] at g
    rw [show p-1-t=p-(t+1) by omega,Nat.sub_mul,Nat.succ_mul t]
    omega
  have a : O.s i=O.s t+O.s u := O.splitDigit i m
  have b : O.s ((p-1-t)*R+(R-1-u))=O.s (p-1-t)+O.s (R-1-u) :=
    O.prefixSum _ m _ (by change _<R;omega)
  have c : O.s (R-1-u)+O.s u=7*m := O.complement m u len
  rw [a,e,b]
  omega

private theorem last (hm : 3≤m) (pair : Match p q)
    (room : V<8^m) (le : q*8^m≤x+1+V)
    (post : ∀ u≤V, ∀ z : Nat, z+(7*m+7)≤u+O.s u → z+O.s z+1<7*m+7) :
    ∃ t y, t≤2 ∧ q*8^m≤y ∧ Path 3 (p*8^m) x (p*8^m+t) y := by
  let C := p*8^m
  let B := q*8^m
  by_cases done : B≤x
  · exact ⟨0,x,by decide,done,.refl _ _⟩
  obtain ⟨_,hq,_,_,budget⟩ := digits pair
  have size : 8*8^m≤B := Nat.mul_le_mul_right _ (by unfold Match at pair;omega : 8≤q)
  have big : 512≤8^m := O.pow_mono hm
  change B≤x+1+V at le
  let u := B-1-x
  have hu : u≤V := by change B≤x+1+V at le;unfold u;omega
  have d := below hq (show u<8^m by omega)
  rw [show q*8^m-1-u=x by change B-1-u=x;unfold u;omega] at d
  have e : O.s C=O.s p := by
    have f : O.s (C+0)=O.s p+O.s 0 := O.prefixSum p m _ (O.pow_pos _)
    simpa only [Nat.add_zero,O.s_zero] using f
  let y := x+O.s x+3-O.s C
  have step : y+O.s C=x+O.s x+3 := by have := O.s_self u;unfold u y at *;omega
  by_cases hit : B≤y
  · exact ⟨1,y,by decide,hit,.step step (.refl _ _)⟩
  let z := B-1-y
  have lim := post u hu z (by unfold u z at *;omega)
  have g := below hq (Fast.inside (by omega : 2≤m) lim)
  rw [show q*8^m-1-z=y by change B-1-z=y;unfold z;omega] at g
  have clock := Speed.prefixDigits (Nat.dvd_mul_left (8^m) p) (by omega : 1<8^m)
  change O.s (C+1)=O.s C+O.s 1 at clock
  rw [show O.s 1=1 from O.small 1 O.nontriv] at clock
  let w := y+O.s y+3-O.s (C+1)
  have high : B≤w := by unfold z w at *;omega
  have eq : w+O.s (C+1)=y+O.s y+3 := by unfold w;omega
  exact ⟨2,w,by decide,high,.step step (.step eq (.refl _ _))⟩

theorem transferTwo {m p q i x : Nat} (hm : 3≤m)
    (pair : p=3 ∧ q=8 ∨ p=9 ∧ q=16 ∨ p=12 ∧ q=24 ∨ p=1 ∧ q=8 ∨ p=4 ∧ q=16 ∨ p=2 ∧ q=64 ∨ p=3 ∧ q=16 ∨ p=2 ∧ q=8)
    (time : i≤p*8^m) (since : p/8*8*8^m≤i) (top : q*8^m≤x) :
    ∃ t y, t≤2 ∧ q*8^m≤y ∧ Path 3 i x (p*8^m+t) y := by
  obtain ⟨V,room,rev,post⟩ := Fast.fastBand m (by omega)
  obtain ⟨f,g⟩ := rev (-7) (by decide)
  obtain ⟨_,hq,low,pre,_⟩ := digits (show Match p q from pair)
  have size : 8^m≤q*8^m := Nat.le_mul_of_pos_left _ hq
  have big : 512≤8^m := O.pow_mono hm
  suffices run : ∀ n l v, l+n=p*8^m → p/8*8*8^m≤l → q*8^m≤v+1+f n →
      ∃ t y, t≤2 ∧ q*8^m≤y ∧ Path 3 l v (p*8^m+t) y from
    run (p*8^m-i) i x (by omega) since (by omega)
  intro n
  induction n with
  | zero =>
    intro l v clock _ bound
    rw [Nat.add_zero] at clock
    subst l
    have := (g 0).2.1
    exact last hm pair room (by omega) post
  | succ n ih =>
    intro l v clock start bound
    have clk := backwards pair (show l+1+n=p*8^m by omega) start
    have floor := (g n).1
    have := (g n).2.1
    have := (g (n+1)).2.1
    have progress : q*8^m+O.s l≤v+O.s v+3+1+f n := by
      by_cases high : q*8^m≤v
      · omega
      let r := q*8^m-1-v
      have le : r≤f (n+1) := by unfold r;omega
      have s := (g n).2.2 r le (by intro h;cases h)
      unfold ZeroCycle.Short.Radix.F at s
      have t := below hq (show r<8^m by omega)
      rw [show q*8^m-1-r=v by unfold r;omega] at t
      unfold r at *
      omega
    let w := v+O.s v+3-O.s l
    have step : w+O.s l=v+O.s v+3 := by unfold w;omega
    obtain ⟨t,y,lim,high,path⟩ := ih (l+1) w (by omega) (by omega) (by omega)
    exact ⟨t,y,lim,high,.step step path⟩

theorem transfer {m p q i x : Nat} (hm : 4≤m)
    (pair : p=3 ∧ q=8 ∨ p=9 ∧ q=16 ∨ p=12 ∧ q=24 ∨ p=1 ∧ q=8 ∨ p=4 ∧ q=16)
    (time : i≤p*8^m) (since : p/8*8*8^m≤i) (top : q*8^m≤x) :
    ∃ t y, t≤3 ∧ q*8^m≤y ∧ Path 3 i x (p*8^m+t) y := by
  obtain ⟨t,y,l,h,r⟩ := transferTwo (by omega : 3≤m) (p:=p) (q:=q) (by
    rcases pair with h|h|h|h|h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr (.inl h))))) time since top
  exact ⟨t,y,by omega,h,r⟩

end Classification.Octal.Early

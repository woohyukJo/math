import Classification.Decimal.Gate.Pair

namespace Classification.Decimal.Restart
open Ascend Speed

variable {m V S i x : Nat} {f : Nat → Nat}

private theorem nineSum (p : Nat) : D.s (9*10^p)=9 := by
  have g : D.s (9*10^p+0)=D.s 9+D.s 0 := D.prefixSum 9 p 0 (D.pow_pos p)
  simpa only [Nat.add_zero,D.s_zero,show D.s 9=9 from D.small 9 (by decide)] using g

private theorem beforeNine (p : Nat) : D.s (9*10^p-1)=9*p+8 := by
  have s : 0<10^p := D.pow_pos _
  have f : D.s (8*10^p+(10^p-1))=D.s 8+D.s (10^p-1) :=
    D.prefixSum 8 p _ (by change _<10^p;omega)
  have g : D.s (10^p-1-0)+D.s 0=9*p := D.complement p 0 s
  rw [Nat.sub_zero,D.s_zero,Nat.add_zero] at g
  rw [show 9*10^p-1=8*10^p+(10^p-1) by omega,f,g,show D.s 8=8 from D.small 8 (by decide)]
  omega

theorem pairNine (hm : 3≤m) : Pair m 3 (10^(m+1)) (9*10^m) := by
  have d := beforeNine m
  have c : D.s (10^(m+1)-1)+D.s 0=9*(m+1) := D.complement (m+1) 0 (D.pow_pos _)
  have h : D.s (10^(m+1))=1 := D.powSum _
  have : 0<10^m := D.pow_pos _
  refine ⟨by omega,Nat.pow_dvd_pow 10 (by omega),Nat.dvd_mul_left _ _,by omega,?_,by omega,by omega⟩
  omega

/-- Keep the attained level 9R within a reverse ceiling until U=10R.
    The clock uses m+1 digits while the position uses only m. -/
theorem hold (hm : 3≤m) (ctl : Control m V S f)
    (time : i≤10^(m+1)) (height : 9*10^m≤x) :
    ∃ y, 9*10^m≤y+1+V ∧ Path 3 i x (10^(m+1)) y := by
  obtain ⟨g,b⟩ := ctl.wide hm
  have pre := (pairNine hm).pre
  have room := ctl.room
  have linear : 9*(m+1)≤10^m := by have := Envelope.growth m hm;omega
  suffices go : ∀ n t z, t+n=10^(m+1) → 9*10^m≤z+1+g n →
      ∃ y, 9*10^m≤y+1+V ∧ Path 3 t z (10^(m+1)) y from
    go (10^(m+1)-i) i x (by omega) (by omega)
  intro n
  induction n with
  | zero =>
    intro t z e low
    rw [Nat.add_zero] at e;subst t
    have := b.bound 0 (Nat.zero_le _)
    exact ⟨z,by omega,.refl _ _⟩
  | succ n ih =>
    intro t z e low
    have small : n<10^(m+1) := by omega
    have cap := b.bound n (by omega)
    have cost : D.s (10^(m+1)-1-n)+D.s n=9*(m+1) := D.complement _ _ small
    rw [show 10^(m+1)-1-n=t by omega] at cost
    have goal : 9*10^m+D.s t≤z+D.s z+3+1+g n := by
      by_cases top : 9*10^m≤z
      · by_cases far : 10*10^m≤z
        · omega
        have d := prefixDigits (Nat.dvd_mul_left (10^m) 9) (show z-9*10^m<10^m by omega)
        rw [Nat.add_sub_of_le top,nineSum] at d
        have := b.fall n small
        omega
      let r := 9*10^m-1-z
      have := b.bound (n+1) small
      have q := leftDigits (Nat.dvd_mul_left (10^m) 9) (by omega) (show r<10^m by unfold r;omega)
      rw [show 9*10^m-1-r=z by unfold r;omega,beforeNine] at q
      have := b.stay n small r (by unfold r;omega)
      unfold r at *;omega
    let y := z+D.s z+3-D.s t
    have step : y+D.s t=z+D.s z+3 := by unfold y;omega
    obtain ⟨v,h,p⟩ := ih (t+1) y (by omega) (by omega)
    exact ⟨v,h,.step step p⟩

/-- For m=3 even a uniform decrease of 15 suffices in four steps. -/
private theorem tinyReturn (le : 9*10^3≤x+1+58) :
    ∃ i y, i≤4 ∧ 9*10^3≤y ∧ Path 3 (10^4) x (10^4+i) y := by
  let B := 9*10^3
  suffices go : ∀ n t z, t+n=4 → B≤z+15*n →
      ∃ i y, i≤4 ∧ B≤y ∧ Path 3 (10^4+t) z (10^4+i) y from
    go 4 0 x rfl (by unfold B;omega)
  intro n
  induction n with
  | zero =>
    intro t z time bound
    exact ⟨t,z,by omega,by omega,.refl _ _⟩
  | succ n ih =>
    intro t z time bound
    by_cases high : B≤z
    · exact ⟨t,z,by omega,high,.refl _ _⟩
    let r := B-1-z
    have small : r<60 := by unfold r;omega
    have d := leftDigits (Nat.dvd_mul_left (10^3) 9) (by decide) (show r<10^3 by omega)
    rw [show 9*10^3-1-r=z by unfold r B at *;omega,beforeNine] at d
    have : D.s r≤14 := by rw [digit (by omega)];unfold sum;omega
    have s := prefixDigits (Nat.dvd_refl (10^4)) (show t<10^4 by omega)
    rw [show D.s (10^4)=1 from D.powSum _,D.small t (by change t<10;omega)] at s
    let y := z+D.s z+3-D.s (10^4+t)
    have eq : y+D.s (10^4+t)=z+D.s z+3 := by unfold y;omega
    obtain ⟨i,v,lim,hit,path⟩ := ih (t+1) y (by omega) (by omega)
    exact ⟨i,v,lim,hit,.step eq path⟩

theorem available (hm : 3≤m) (time : i≤10^(m+1)) (top : 9*10^m≤x) :
    ∃ t z, t≤11 ∧ (m=3 → t≤4) ∧ 9*10^m≤z ∧ Path 3 i x (10^(m+1)+t) z := by
  obtain ⟨V,S,f,ctl⟩ := control m (by omega)
  obtain ⟨y,le,path⟩ := hold hm ctl time top
  by_cases tiny : m=3
  · subst m
    have := ctl.three rfl
    obtain ⟨t,z,h,up,q⟩ := tinyReturn (by omega : 9*10^3≤y+1+58)
    exact ⟨t,z,by omega,by omega,up,path.trans q⟩
  by_cases hit : 9*10^m≤y
  · exact ⟨0,y,by decide,by omega,hit,path⟩
  let r := 9*10^m-1-y
  have gr : 9*10^m-1-r=y := by unfold r;omega
  obtain ⟨j,z,prog,lim,_,up,q⟩ := Speed.after (pairNine hm) ctl (show r≤V by unfold r;omega)
  rw [gr] at q
  refine ⟨j-10^(m+1),z,by omega,by omega,up,?_⟩
  rw [Nat.add_sub_of_le (Nat.le_of_lt prog)]
  exact path.trans q

end Classification.Decimal.Restart

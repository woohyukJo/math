import Classification.OctalRestartLocal
namespace Classification.Octal.Restart
open Ascend Speed

variable {m a V S i x j : Nat} {f : Nat → Nat}

theorem pairSeven (hm : 3≤m) (ha : 1≤a) : Pair m (a+1) (8^(m+1)) (7*8^m) := by
  have d := beforeSeven m
  have c : O.s (8^(m+1)-1)+O.s 0=7*(m+1) := O.complement (m+1) 0 (O.pow_pos _)
  have h : O.s (8^(m+1))=1 := O.powSum _
  have : 0<8^m := O.pow_pos _
  refine ⟨by omega,Nat.pow_dvd_pow 8 (by omega),Nat.dvd_mul_left _ _,by omega,?_,by omega,by omega⟩
  omega

/-- Keep the attained level 7R within a reverse ceiling until U=8R.
    The clock uses m+1 digits while the position uses only m. -/
theorem hold (hm : 3≤m) (ha : 1≤a) (ctl : Control m V S f)
    (time : i≤8^(m+1)) (height : 7*8^m≤x) :
    ∃ y, 7*8^m≤y+1+V ∧ Path (a+1) i x (8^(m+1)) y := by
  obtain ⟨g,b⟩ := ctl.wide hm
  have pre := (pairSeven hm ha).pre
  have room := ctl.room
  have linear : 7*(m+1)≤8^m := by have := Envelope.growth m hm;omega
  suffices go : ∀ n t z, t+n=8^(m+1) → 7*8^m≤z+1+g n →
      ∃ y, 7*8^m≤y+1+V ∧ Path (a+1) t z (8^(m+1)) y from
    go (8^(m+1)-i) i x (by omega) (by omega)
  intro n
  induction n with
  | zero =>
    intro t z e low
    rw [Nat.add_zero] at e;subst t
    have := b.bound 0 (Nat.zero_le _)
    exact ⟨z,by omega,.refl _ _⟩
  | succ n ih =>
    intro t z e low
    have small : n<8^(m+1) := by omega
    have cap := b.bound n (by omega)
    have cost : O.s (8^(m+1)-1-n)+O.s n=7*(m+1) := O.complement _ _ small
    rw [show 8^(m+1)-1-n=t by omega] at cost
    have goal : 7*8^m+O.s t≤z+O.s z+(a+1)+1+g n := by
      by_cases top : 7*8^m≤z
      · by_cases far : 8*8^m≤z
        · omega
        have d := prefixDigits (Nat.dvd_mul_left (8^m) 7) (show z-7*8^m<8^m by omega)
        rw [Nat.add_sub_of_le top,sevenSum] at d
        have := b.fall n small
        omega
      let r := 7*8^m-1-z
      have := b.bound (n+1) small
      have q := leftDigits (Nat.dvd_mul_left (8^m) 7) (by omega) (show r<8^m by unfold r;omega)
      rw [show 7*8^m-1-r=z by unfold r;omega,beforeSeven] at q
      have := b.stay n small r (by unfold r;omega)
      unfold r at *;omega
    let y := z+O.s z+(a+1)-O.s t
    have step : y+O.s t=z+O.s z+(a+1) := by unfold y;omega
    obtain ⟨v,h,p⟩ := ih (t+1) y (by omega) (by omega)
    exact ⟨v,h,.step step p⟩

/-- At m=3 four steps suffice. The available decreases 14,13,12,11
    sum to 50, strictly more than the starting deficit bound 49. -/
theorem tinyReturn (ha : 1≤a) (le : 7*8^3≤x+1+49) :
    ∃ i y, i≤4 ∧ 7*8^3≤y ∧ Path (a+1) (8^4) x (8^4+i) y := by
  let debt : Nat → Nat := fun t => [49,35,22,10,0][t]?.getD 0
  let B := 7*8^3
  have improve (t : Nat) (ht : t<4) :
      debt t+1+t≤14+(if t=3 then 0 else debt (t+1)+1) := by
    rcases (show t=0 ∨ t=1 ∨ t=2 ∨ t=3 by omega) with rfl|rfl|rfl|rfl <;> unfold debt <;> decide
  suffices go : ∀ n t z, t+n=4 → B≤z+(if t=4 then 0 else debt t+1) →
      ∃ i y, i≤4 ∧ B≤y ∧ Path (a+1) (8^4+t) z (8^4+i) y from
    go 4 0 x rfl (by change 7*8^3≤x+50;omega)
  intro n
  induction n with
  | zero =>
    intro t z time bound
    rw [if_pos (show t=4 by omega),Nat.add_zero] at bound
    exact ⟨t,z,by omega,bound,.refl _ _⟩
  | succ n ih =>
    intro t z time bound
    by_cases high : B≤z
    · exact ⟨t,z,by omega,high,.refl _ _⟩
    have ht : t<4 := by omega
    rw [if_neg (by omega : t≠4)] at bound
    have : debt t≤49 := by
      rcases (show t=0 ∨ t=1 ∨ t=2 ∨ t=3 by omega) with rfl|rfl|rfl|rfl <;> unfold debt <;> decide
    let r := B-1-z
    have small : r<64 := by unfold r;omega
    have d := leftDigits (Nat.dvd_mul_left (8^3) 7) (by decide) (show r<8^3 by omega)
    rw [show 7*8^3-1-r=z by unfold r B at *;omega,beforeSeven] at d
    have : O.s r≤14 := O.lowDigits 2 _ small
    have s := prefixDigits (Nat.dvd_refl (8^4)) (show t<8^4 by omega)
    rw [show O.s (8^4)=1 from O.powSum _,O.small t (by change t<8;omega)] at s
    let y := z+O.s z+(a+1)-O.s (8^4+t)
    have eq : y+O.s (8^4+t)=z+O.s z+(a+1) := by unfold y;omega
    have g := improve t ht
    obtain ⟨i,v,lim,hit,path⟩ := ih (t+1) y (by omega) (by split at g <;> split <;> omega)
    exact ⟨i,v,lim,hit,.step eq path⟩

end Classification.Octal.Restart

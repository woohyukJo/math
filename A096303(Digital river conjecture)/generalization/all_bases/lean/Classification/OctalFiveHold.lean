import Classification.OctalNoMiddle

namespace Classification.Octal.FiveHold
open Ascend Speed

variable {m i x V S : Nat} {f : Nat → Nat}

theorem beforeFive (m : Nat) : O.s (5*8^m-1)=7*m+4 := by
  have pos : 0<8^m := O.pow_pos _
  have split : O.s (4*8^m+(8^m-1))=O.s 4+O.s (8^m-1) :=
    O.prefixSum 4 m _ (by change _<8^m;omega)
  have low : O.s (8^m-1-0)+O.s 0=7*m := O.complement m 0 pos
  rw [Nat.sub_zero,O.s_zero,Nat.add_zero] at low
  rw [show 5*8^m-1=4*8^m+(8^m-1) by omega,split,low,
      show O.s 4=4 from O.small _ (by decide)]
  omega

/-- The reverse deficit below 5R has coefficient -1 because the
    clock has m+1 digits and the position boundary has leading digit 5.
    A fresh fall also pays the digit cost of the current clock. -/
theorem holdAt (hm : 3≤m) (ctl : Control m V S f)
    (time : i≤8^(m+1)) (height : 5*8^m≤x) :
    ∃ y, 5*8^m≤y+1+V ∧ Path 4 i x (8^(m+1)) y := by
  obtain ⟨g,b⟩ := ctl.wide hm
  have room := ctl.room
  have linear : 7*(m+1)≤8^m := by have := Envelope.growth m hm;omega
  have pos : 0<8^m := O.pow_pos _
  suffices go : ∀ n t z, t+n=8^(m+1) → 5*8^m≤z+1+g n →
      ∃ y, 5*8^m≤y+1+V ∧ Path 4 t z (8^(m+1)) y from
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
    have goal : 5*8^m+O.s t≤z+O.s z+4+1+g n := by
      by_cases top : 5*8^m≤z
      · by_cases far : 8*8^m≤z
        · omega
        have hi : z/8^m<8 := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
        have lo : 5≤z/8^m := (Nat.le_div_iff_mul_le pos).mpr top
        have d : O.s z=O.s (z/8^m)+O.s (z%8^m) := O.splitDigit z m
        rw [O.small _ hi] at d
        have := b.fall n small
        omega
      let r := 5*8^m-1-z
      have := b.bound (n+1) small
      have q := leftDigits (Nat.dvd_mul_left (8^m) 5) (by omega) (show r<8^m by unfold r;omega)
      rw [show 5*8^m-1-r=z by unfold r;omega,beforeFive] at q
      have := b.stay n small r (by unfold r;omega)
      unfold r at *;omega
    let y := z+O.s z+4-O.s t
    have step : y+O.s t=z+O.s z+4 := by unfold y;omega
    obtain ⟨v,h,p⟩ := ih (t+1) y (by omega) (by omega)
    exact ⟨v,h,.step step p⟩

theorem hold (hm : 64≤m) (bound : GateBound.Tight m)
    (time : i≤8^(m+1)) (height : 5*8^m≤x) :
    ∃ y, 5*8^m≤y+1+14*(m+1) ∧ Path 4 i x (8^(m+1)) y := by
  obtain ⟨V,S,f,ctl,small⟩ := bound
  obtain ⟨y,g,p⟩ := holdAt (by omega : 3≤m) ctl time height
  exact ⟨y,by omega,p⟩

theorem eventually : ∃ L, ∀ m≥L, ∀ i x, i≤8^(m+1) → 5*8^m≤x →
    ∃ y, 5*8^m≤y+1+14*(m+1) ∧ Path 4 i x (8^(m+1)) y := by
  obtain ⟨L,t⟩ := GateBound.tight
  refine ⟨L+64,?_⟩
  intro m hm i x time height
  exact hold (by omega : 64≤m) (t _ (by omega)) time height

end Classification.Octal.FiveHold

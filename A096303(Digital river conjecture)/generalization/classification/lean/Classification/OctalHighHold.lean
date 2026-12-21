import Classification.OctalNoMiddle

namespace Classification.Octal.High
open Ascend Speed

variable {m p q i x : Nat}

theorem boundaryDigits (t m : Nat) (ht : 0<t) :
    O.s (t*8^m-1)=O.s (t-1)+7*m := by
  have pos : 0<8^m := O.pow_pos _
  have split : O.s ((t-1)*8^m+(8^m-1))=O.s (t-1)+O.s (8^m-1) :=
    O.prefixSum (t-1) m _ (by change _<8^m;omega)
  have high : t*8^m=(t-1)*8^m+8^m := by
    rw [← Nat.succ_mul,show (t-1).succ=t by omega]
  have low : O.s (8^m-1-0)+O.s 0=7*m := O.complement m 0 pos
  rw [Nat.sub_zero,O.s_zero,Nat.add_zero] at low
  rw [show t*8^m-1=(t-1)*8^m+(8^m-1) by omega,split,low]

/-- At the next smaller scale carry the recovery budget, without
    replacing it by a fixed multiple of the height exponent. -/
def Near (m B x : Nat) :=
  ∃ V S : Nat, B≤x+1+V ∧ V<8^m ∧ (∀ z≤V, O.s z≤S) ∧ V+9*S<9*(7*m)

theorem hold (hm : 3≤m)
    (pair : q=14 ∨ q=21 ∨ q=70)
    (time : i≤8*8^m) (top : q*8^m≤x) :
    ∃ y, Near m (q*8^m) y ∧ Path 3 i x (8*8^m) y := by
  obtain ⟨V,S,f,ctl⟩ := control m (by omega)
  obtain ⟨g,b⟩ := ctl.wide (by omega)
  have size := ctl.room
  have pos : 0<8^m := O.pow_pos _
  have I : 0<8*8^m := by omega
  have J : 8^m≤q*8^m := Nat.le_mul_of_pos_left _ (by omega)
  have clockDiv : 8^(m+1) ∣ 8*8^m := by rw [Nat.pow_succ'];exact Nat.dvd_refl _
  have weights : O.s (q-1)=6 ∧ O.s q=7 := by
    rcases pair with rfl|rfl|rfl <;>
      rw [digEq _ (by decide),digEq _ (by decide)] <;> decide
  have grow : 16*m+16<8^m := by
    exact O.linearGrowth m hm
  suffices go : ∀ n t z, t+n=8*8^m → n≤8^(m+1) → q*8^m≤z+1+g n →
      ∃ y, Near m (q*8^m) y ∧ Path 3 t z (8*8^m) y from
    go (8*8^m-i) i x (by omega) (by rw [Nat.pow_succ'];omega) (by omega)
  intro n
  induction n with
  | zero =>
    intro t z e _ low
    rw [Nat.add_zero] at e;subst t
    have := b.bound 0 (Nat.zero_le _)
    exact ⟨z,⟨V,S,by omega,size,ctl.digits,ctl.nine⟩,.refl _ _⟩
  | succ n ih =>
    intro t z e small low
    have cap := b.bound n (by omega)
    have cost := leftDigits clockDiv I (show n<8^(m+1) from small)
    rw [show 8*8^m-1-n=t by omega,boundaryDigits 8 m (by decide),
      show O.s (8-1)=7 from O.small 7 (by decide)] at cost
    have goal : q*8^m+O.s t≤z+O.s z+3+1+g n := by
      by_cases reached : q*8^m≤z
      · have := b.fall n small
        by_cases far : q*8^m+8^m≤z
        · omega
        have d : O.s (q*8^m+(z-q*8^m))=O.s q+O.s (z-q*8^m) :=
          O.prefixSum _ m _ (by change _<8^m;omega)
        rw [Nat.add_sub_of_le reached] at d
        omega
      let r := q*8^m-1-z
      have := b.bound (n+1) small
      have d := leftDigits (Nat.dvd_mul_left (8^m) q) (by omega)
        (show r<8^m by unfold r;omega)
      rw [show q*8^m-1-r=z by unfold r;omega,boundaryDigits q m (by omega)] at d
      have := b.stay n small r (by unfold r;omega)
      unfold r at *;omega
    let y := z+O.s z+3-O.s t
    have step : y+O.s t=z+O.s z+3 := by unfold y;omega
    obtain ⟨v,h,r⟩ := ih (t+1) y (by omega) (by omega) (by omega)
    exact ⟨v,h,.step step r⟩

end Classification.Octal.High

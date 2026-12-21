import Classification.OctalNoMiddle

namespace Classification.Octal.Early
open Ascend Speed

variable {m p q i x : Nat}

private theorem boundaryDigits (t m : Nat) (ht : 0<t) :
    O.s (t*8^m-1)=O.s (t-1)+7*m := by
  have pos : 0<8^m := O.pow_pos _
  have split : O.s ((t-1)*8^m+(8^m-1))=O.s (t-1)+O.s (8^m-1) :=
    O.prefixSum (t-1) m _ (by change _<8^m;omega)
  have high : t*8^m=(t-1)*8^m+8^m := by
    rw [← Nat.succ_mul,show (t-1).succ=t by omega]
  have low : O.s (8^m-1-0)+O.s 0=7*m := O.complement m 0 pos
  rw [Nat.sub_zero,O.s_zero,Nat.add_zero] at low
  rw [show t*8^m-1=(t-1)*8^m+(8^m-1) by omega,split,low]

/-- In these three transfers the clock has one extra free digit.
    The difference of the two left digit sums is exactly two, so
    the coefficient-three comparison gives reverse coefficient -1. -/
theorem holdWide (hm : 3≤m)
    (pair : p=8 ∧ q=13 ∨ p=16 ∧ q=28 ∨ p=8 ∧ q=20 ∨ p=16 ∧ q=84)
    (time : i≤p*8^m) (since : p*8^m≤i+8*8^m) (top : q*8^m≤x) :
    ∃ y, (q-1)*8^m≤y ∧ Path 3 i x (p*8^m) y := by
  obtain ⟨V,S,f,ctl⟩ := control (m+1) (by omega)
  have b := ctl.cap
  have size : V<8^m := by
    have := ctl.nine
    by_cases d : m=3
    · subst m;omega
    by_cases e : m=4
    · subst m;omega
    have g : 300*m+600<8^m := Reverse.growth O m (by omega)
    omega
  have pos : 0<8^m := O.pow_pos _
  have I : 0<p*8^m := Nat.mul_pos (by omega) pos
  have J : 8^m≤q*8^m := Nat.le_mul_of_pos_left _ (by omega)
  have clockDiv : 8^(m+1) ∣ p*8^m := by
    rw [Nat.pow_succ',Nat.mul_comm 8,Nat.mul_comm p]
    exact Nat.mul_dvd_mul_left _ (by omega : 8 ∣ p)
  have weights : O.s (p-1)≤8 ∧ O.s (p-1)=O.s (q-1)+2 := by
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rw [digEq _ (by decide),digEq _ (by decide)] <;> decide
  suffices go : ∀ n t z, t+n=p*8^m → n≤8^(m+1) → q*8^m≤z+1+f n →
      ∃ y, (q-1)*8^m≤y ∧ Path 3 t z (p*8^m) y from
    go (p*8^m-i) i x (by omega) (by rw [Nat.pow_succ];omega) (by omega)
  intro n
  induction n with
  | zero =>
    intro t z e _ low
    rw [Nat.add_zero] at e;subst t
    have := b.bound 0 (Nat.zero_le _)
    exact ⟨z,by rw [Nat.sub_mul,Nat.one_mul];omega,.refl _ _⟩
  | succ n ih =>
    intro t z e small low
    have cap := b.bound n (by omega)
    have cost := leftDigits clockDiv I (show n<8^(m+1) from small)
    rw [show p*8^m-1-n=t by omega,boundaryDigits p m (by omega)] at cost
    have goal : q*8^m+O.s t≤z+O.s z+3+1+f n := by
      by_cases reached : q*8^m≤z
      · have := b.fall n small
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
    obtain ⟨v,h,g⟩ := ih (t+1) y (by omega) (by omega) (by omega)
    exact ⟨v,h,.step step g⟩

theorem hold (hm : 4≤m)
    (pair : p=8 ∧ q=13 ∨ p=16 ∧ q=28 ∨ p=8 ∧ q=20)
    (time : i≤p*8^m) (since : p*8^m≤i+5*8^m) (top : q*8^m≤x) :
    ∃ y, (q-1)*8^m≤y ∧ Path 3 i x (p*8^m) y := by
  exact holdWide (by omega : 3≤m) (by omega) time (by omega) top

end Classification.Octal.Early

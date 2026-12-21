import Classification.Decimal.Early.Control

namespace Classification.Decimal.Early
open Ascend

private theorem boundaryDigits (t m : Nat) (ht : 0<t) :
    D.s (t*10^m-1)=D.s (t-1)+9*m := by
  have pos : 0<10^m := D.pow_pos _
  have split : D.s ((t-1)*10^m+(10^m-1))=D.s (t-1)+D.s (10^m-1) :=
    D.prefixSum (t-1) m _ (by change _<10^m;omega)
  have high : t*10^m=(t-1)*10^m+10^m := by
    rw [← Nat.succ_mul,show (t-1).succ=t by omega]
  have low : D.s (10^m-1-0)+D.s 0=9*m := D.complement m 0 pos
  rw [Nat.sub_zero,D.s_zero,Nat.add_zero] at low
  rw [show t*10^m-1=(t-1)*10^m+(10^m-1) by omega,split,low]

/-- In each row the left digit sum at the clock boundary exceeds
    that at the target by two. A deficit below the target therefore
    has reverse coefficient -3, covered by the bound for -2. -/
theorem hold {m a b i x : Nat} (hm : 3≤m)
    (row : (a=10 ∧ b=17) ∨ (a=20 ∧ b=36) ∨ (a=10 ∧ b=26))
    (lo : a*10^m≤i+7*10^m) (hi : i≤a*10^m) (top : b*10^m≤x) :
    ∃ y, (b-1)*10^m≤y ∧ Path 5 i x (a*10^m) y := by
  obtain ⟨p,V,rev,_,_,_,budget⟩ := profile (by omega : 4≤m+2)
  have size : V<10^m := by
    by_cases d : m=3
    · subst m;omega
    by_cases e : m=4
    · subst m;omega
    have g : 300*m+600<10^m := Reverse.growth D m (by omega)
    omega
  obtain ⟨f,ctl⟩ := ceilingOfRev (10^(m+1)) rev
  have pos : 0<10^m := D.pow_pos _
  have I : 0<a*10^m := Nat.mul_pos (by omega) pos
  have J : 10^m≤b*10^m := Nat.le_mul_of_pos_left _ (by omega)
  have clockDiv : 10^(m+1) ∣ a*10^m := by
    rw [Nat.pow_succ',Nat.mul_comm 10,Nat.mul_comm a]
    exact Nat.mul_dvd_mul_left _ (by omega : 10 ∣ a)
  have weights : D.s (a-1)≤10 ∧ D.s (a-1)=D.s (b-1)+2 := by
    rcases row with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rw [digEq _ (by decide),digEq _ (by decide)] <;> decide
  suffices go : ∀ n t z, t+n=a*10^m → n≤10^(m+1) → b*10^m≤z+1+f n →
      ∃ y, (b-1)*10^m≤y ∧ Path 5 t z (a*10^m) y from
    go (a*10^m-i) i x (by omega) (by rw [Nat.pow_succ];omega) (by omega)
  intro n
  induction n with
  | zero =>
    intro t z e _ low
    rw [Nat.add_zero] at e;subst t
    have := ctl.bound 0 (Nat.zero_le _)
    exact ⟨z,by rw [Nat.sub_mul,Nat.one_mul];omega,.refl _ _⟩
  | succ n ih =>
    intro t z e small low
    have cap := ctl.bound n (by omega)
    have cost := leftDigits clockDiv I (show n<10^(m+1) from small)
    rw [show a*10^m-1-n=t by omega,boundaryDigits a m (by omega)] at cost
    have goal : b*10^m+D.s t≤z+D.s z+5+1+f n := by
      by_cases reached : b*10^m≤z
      · have := ctl.fall n small
        omega
      let r := b*10^m-1-z
      have := ctl.bound (n+1) small
      have d := leftDigits (Nat.dvd_mul_left (10^m) b) (by omega)
        (show r<10^m by unfold r;omega)
      rw [show b*10^m-1-r=z by unfold r;omega,boundaryDigits b m (by omega)] at d
      have := ctl.stay n small r (by unfold r;omega)
      unfold r at *;omega
    let y := z+D.s z+5-D.s t
    have step : y+D.s t=z+D.s z+5 := by unfold y;omega
    obtain ⟨v,h,g⟩ := ih (t+1) y (by omega) (by omega) (by omega)
    exact ⟨v,h,.step step g⟩

end Classification.Decimal.Early

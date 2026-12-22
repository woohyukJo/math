import Classification.Decimal.Early.Recover
import Classification.Decimal.Early.Control

namespace Classification.Decimal.Early
open Ascend

private theorem predSum {a : Nat} (ha : 0<a) (m : Nat) :
    D.s (a*10^m-1)=D.s (a-1)+9*m := by
  have pos : 0<10^m := D.pow_pos _
  have endp : D.s (10^m-1)=9*m := by
    have g : D.s (10^m-1-0)+D.s 0=9*m := D.complement m 0 pos
    simpa only [Nat.sub_zero,D.s_zero,Nat.add_zero] using g
  have e : (a-1)*10^m+10^m=a*10^m := by rw [← Nat.succ_mul,show (a-1).succ=a by omega]
  have digits : D.s ((a-1)*10^m+(10^m-1))=D.s (a-1)+D.s (10^m-1) :=
    D.prefixSum _ m _ (by change _<10^m;omega)
  rw [show a*10^m-1=(a-1)*10^m+(10^m-1) by omega,digits,endp]

/-- The leading quotient of t stays in the same decimal decade as a−1.
    Subtracting it from a−1 therefore requires no borrow. -/
private theorem clockDigits {a m t j : Nat} (ha : 0<a) (lt : a<20)
    (lo : a/10*10*10^m≤t) (time : t+j+1=a*10^m) :
    D.s t+D.s j=D.s (a*10^m-1) := by
  let q := t/10^m
  let u := t%10^m
  have pos : 0<10^m := D.pow_pos _
  have left : a/10*10≤q := (Nat.le_div_iff_mul_le pos).mpr lo
  have right : q<a := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
  have low : u<10^m := Nat.mod_lt _ pos
  have mul : q*10^m+u=t := by unfold q u;rw [Nat.mul_comm,Nat.div_add_mod]
  have ext : (a-1-q)*10^m+q*10^m+10^m=a*10^m := by
    rw [← Nat.add_mul,← Nat.succ_mul,show (a-1-q+q).succ=a by omega]
  have split : j=(a-1-q)*10^m+(10^m-1-u) := by omega
  have d : D.s t=D.s q+D.s u := by
    rw [← mul];exact D.prefixSum q m u low
  have e : D.s j=D.s (a-1-q)+D.s (10^m-1-u) := by
    rw [split];exact D.prefixSum _ m _ (by change _<10^m;omega)
  have suffix : D.s (10^m-1-u)+D.s u=9*m := D.complement m u low
  have leading : D.s q+D.s (a-1-q)=D.s (a-1) := by
    rw [digit (by omega : q<100),digit (by omega : a-1-q<100),
      digit (by omega : a-1<100)]
    unfold sum;omega
  rw [d,e,predSum ha];omega

theorem pair {m a b i x : Nat} (hm : 3≤m)
    (row : (a=3 ∧ b=10) ∨ (a=11 ∧ b=20) ∨ (a=14 ∧ b=30) ∨
      (a=1 ∧ b=10) ∨ (a=4 ∧ b=20))
    (lo : a/10*10*10^m≤i) (hi : i≤a*10^m) (top : b*10^m≤x) :
    ∃ t y, t≤2 ∧ b*10^m≤y ∧ Path 5 i x (a*10^m+t) y := by
  let C := a*10^m
  let B := b*10^m
  have ha : 0<a := by omega
  have hb : 0<b := by omega
  have pos : 0<B := Nat.mul_pos hb (D.pow_pos _)
  have db : 10^m ∣ B := Nat.dvd_mul_left _ b
  have room := Nat.le_of_dvd pos db
  have cSum : D.s C=D.s a := by
    have e : D.s (C+0)=D.s a+D.s 0 := D.prefixSum a m 0 (D.pow_pos _)
    simpa only [Nat.add_zero,D.s_zero] using e
  have budgets : D.s (C-1)≤9*m+4 ∧ D.s (C-1)+12≤D.s (B-1)+5 ∧
      D.s C+9*m+10≤D.s (B-1)+5 := by
    rw [cSum]
    unfold C B
    rw [predSum ha,predSum hb,digit (by omega : a-1<100),
      digit (by omega : b-1<100),digit (by omega : a<100)]
    unfold sum;omega
  obtain ⟨V,S,rev,size,dig,gain⟩ := control m (by omega)
  obtain ⟨f,cap⟩ := rev (-12) (by decide)
  suffices run : ∀ j t z, t+j=C → i≤t → B≤z+1+f j →
      ∃ l y, l≤2 ∧ B≤y ∧ Path 5 t z (C+l) y from
    run (C-i) i x (by unfold C;omega) (Nat.le_refl _) (by unfold B;omega)
  intro j
  induction j with
  | zero =>
    intro t z eq _ low
    rw [Nat.add_zero] at eq
    subst t
    by_cases hit : B≤z
    · exact ⟨0,z,by decide,hit,.refl _ _⟩
    have := (cap 0).2.1
    obtain ⟨k,y,hk,lim,high,path⟩ := twoSteps db pos budgets.2.2 size dig gain
      (by omega : B-1-z≤V)
    rw [show B-1-(B-1-z)=z by omega] at path
    exact ⟨k-C,y,by omega,high,by rw [Nat.add_sub_of_le (by omega : C≤k)];exact path⟩
  | succ j ih =>
    intro t z eq time low
    have clock : D.s t+D.s j=D.s (C-1) :=
      clockDigits ha (by omega) (Nat.le_trans lo time) (by unfold C at eq;omega)
    have next : B+D.s t≤z+D.s z+5+1+f j := by
      by_cases reached : B≤z
      · have := (cap j).1;omega
      let r := B-1-z
      have le : r≤f (j+1) := by unfold r;omega
      have := (cap (j+1)).2.1
      have step := (cap j).2.2 r le (by intro h;cases h)
      unfold ZeroCycle.Short.Radix.F at step
      have e := leftDigits db pos (by omega : r<10^m)
      rw [show B-1-r=z by unfold r;omega] at e
      unfold r at *;omega
    have := (cap j).2.1
    let w := z+D.s z+5-D.s t
    have e : w+D.s t=z+D.s z+5 := by unfold w;omega
    obtain ⟨l,y,lim,high,path⟩ := ih (t+1) w (by omega) (by omega) (by omega)
    exact ⟨l,y,lim,high,.step e path⟩

end Classification.Decimal.Early

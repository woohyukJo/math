import Classification.Seven.Early.Base
import Classification.Seven.Fast.Speed

namespace Classification.Seven.Early

def Pair (d q : Nat) := (d=3 ∧ q=7) ∨ (d=8 ∧ q=14) ∨ (d=11 ∧ q=21) ∨
  (d=1 ∧ q=7) ∨ (d=4 ∧ q=14)

private theorem digit {x : Nat} (lt : x<49) : R.s x=x/7+x%7 := by
  have e : R.s x=R.s (x/7)+x%7 := R.s_div x
  rw [e,R.small (x/7) (by change x/7<7;omega)]

private theorem predSum {a : Nat} (ha : 0<a) (m : Nat) :
    R.s (a*7^m-1)=R.s (a-1)+6*m := by
  have pos : 0<7^m := R.pow_pos _
  have endp : R.s (7^m-1)=6*m := by
    have g : R.s (7^m-1-0)+R.s 0=6*m := R.complement m 0 pos
    simpa only [Nat.sub_zero,R.s_zero,Nat.add_zero] using g
  have e : (a-1)*7^m+7^m=a*7^m := by rw [← Nat.succ_mul,show (a-1).succ=a by omega]
  have digits : R.s ((a-1)*7^m+(7^m-1))=R.s (a-1)+R.s (7^m-1) :=
    R.prefixSum _ m _ (by change _<7^m;omega)
  rw [show a*7^m-1=(a-1)*7^m+(7^m-1) by omega,digits,endp]

/-- The leading quotient of t stays in the same seven-element interval as a−1.
    Subtracting it from a−1 therefore requires no borrow. -/
private theorem clockDigits {a m t j : Nat} (ha : 0<a) (lt : a<14)
    (lo : a/7*7*7^m≤t) (time : t+j+1=a*7^m) :
    R.s t+R.s j=R.s (a*7^m-1) := by
  let q := t/7^m
  let u := t%7^m
  have pos : 0<7^m := R.pow_pos _
  have left : a/7*7≤q := (Nat.le_div_iff_mul_le pos).mpr lo
  have right : q<a := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
  have low : u<7^m := Nat.mod_lt _ pos
  have mul : q*7^m+u=t := by unfold q u;rw [Nat.mul_comm,Nat.div_add_mod]
  have ext : (a-1-q)*7^m+q*7^m+7^m=a*7^m := by
    rw [← Nat.add_mul,← Nat.succ_mul,show (a-1-q+q).succ=a by omega]
  have split : j=(a-1-q)*7^m+(7^m-1-u) := by omega
  have d : R.s t=R.s q+R.s u := by
    rw [← mul];exact R.prefixSum q m u low
  have e : R.s j=R.s (a-1-q)+R.s (7^m-1-u) := by
    rw [split];exact R.prefixSum _ m _ (by change _<7^m;omega)
  have suffix : R.s (7^m-1-u)+R.s u=6*m := R.complement m u low
  have leading : R.s q+R.s (a-1-q)=R.s (a-1) := by
    rw [digit (by omega : q<49),digit (by omega : a-1-q<49),
      digit (by omega : a-1<49)]
    omega
  rw [d,e,predSum ha];omega

private theorem transfer {m a b i x : Nat} (hm : 3≤m) (row : Pair a b)
    (lo : a/7*7*7^m≤i) (hi : i≤a*7^m) (top : b*7^m≤x) :
    ∃ t y, t≤2 ∧ b*7^m≤y ∧ Path 3 i x (a*7^m+t) y := by
  unfold Pair at row
  let C := a*7^m
  let B := b*7^m
  have ha : 0<a := by omega
  have hb : 0<b := by omega
  have pos : 0<B := Nat.mul_pos hb (R.pow_pos _)
  have db : 7^m ∣ B := Nat.dvd_mul_left _ b
  have room := Nat.le_of_dvd pos db
  have cSum : R.s C=R.s a := by
    have e : R.s (C+0)=R.s a+R.s 0 := R.prefixSum a m 0 (R.pow_pos _)
    simpa only [Nat.add_zero,R.s_zero] using e
  have budgets : R.s (C-1)≤6*m+4 ∧ R.s (C-1)+7≤R.s (B-1)+3 ∧
      R.s C+6*m+6≤R.s (B-1)+3 := by
    rw [cSum]
    unfold C B
    rw [predSum ha,predSum hb,digit (by omega : a-1<49),
      digit (by omega : b-1<49),digit (by omega : a<49)]
    omega
  obtain ⟨V,S,rev,size,dig,gain,_⟩ := Fast.control m (by omega)
  obtain ⟨f,cap⟩ := rev (-7) (by decide)
  suffices run : ∀ j t z, t+j=C → i≤t → B≤z+1+f j →
      ∃ l y, l≤2 ∧ B≤y ∧ Path 3 t z (C+l) y from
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
    obtain ⟨k,y,hk,lim,high,path⟩ := Fast.twoSteps db pos budgets.2.2 size dig gain
      (by omega : B-1-z≤V)
    rw [show B-1-(B-1-z)=z by omega] at path
    exact ⟨k-C,y,by omega,high,by rw [Nat.add_sub_of_le (by omega : C≤k)];exact path⟩
  | succ j ih =>
    intro t z eq time low
    have clock : R.s t+R.s j=R.s (C-1) :=
      clockDigits ha (by omega) (Nat.le_trans lo time) (by unfold C at eq;omega)
    have next : B+R.s t≤z+R.s z+3+1+f j := by
      by_cases reached : B≤z
      · have := (cap j).1;omega
      let r := B-1-z
      have le : r≤f (j+1) := by unfold r;omega
      have := (cap (j+1)).2.1
      have step := (cap j).2.2 r le (by intro h;cases h)
      unfold ZeroCycle.Short.Radix.F at step
      have e := leftDigits db pos (by omega : r<7^m)
      rw [show B-1-r=z by unfold r;omega] at e
      unfold r at *;omega
    have := (cap j).2.1
    let w := z+R.s z+3-R.s t
    have e : w+R.s t=z+R.s z+3 := by unfold w;omega
    obtain ⟨l,y,lim,high,path⟩ := ih (t+1) w (by omega) (by omega) (by omega)
    exact ⟨l,y,lim,high,.step e path⟩

theorem regain {m d q i x : Nat} (hm : 3≤m) (pair : Pair d q)
    (lo : (d/7*7)*7^m≤i) (hi : i≤d*7^m) (hit : q*7^m≤x) :
    ∃ j v, j≤2 ∧ Path 3 i x (d*7^m+j) (q*7^m+v) := by
  obtain ⟨j,y,lim,top,path⟩ := transfer hm pair lo hi hit
  exact ⟨j,y-q*7^m,lim,by rw [Nat.add_sub_of_le top];exact path⟩

/-- Just below the first pivot the complementary digits pay for two
    advances, even at the lowest admissible initial height. -/
theorem initialRise {m x : Nat} (hm : 100≤m) (low : 7^m≤x+7*(m+2)+2) :
    ∃ j v, j≤2 ∧ Path 3 0 x j (7^m+v) := by
  by_cases done : 7^m≤x
  · exact ⟨0,x-7^m,by decide,by rw [Nat.add_sub_of_le done];exact .refl _ _⟩
  have big : 300*(m/12)+600<7^(m/12) := Reverse.growth R _ (by omega)
  have gain (t : Nat) (lo : x≤t) (hi : t<7^m) : 11*m≤2*R.s t := by
    have digits : R.s (7^m-1-t)≤6*(m/12) :=
      R.lowDigits (m/12) _ (by change _<7^(m/12);omega)
    have : R.s (7^m-1-t)+R.s t=6*m := R.complement m t hi
    omega
  let y := x+R.s x+3
  have step : y+R.s 0=x+R.s x+3 := by rw [R.s_zero,Nat.add_zero]
  by_cases first : 7^m≤y
  · refine ⟨1,y-7^m,by decide,?_⟩
    rw [Nat.add_sub_of_le first]
    exact .step step (.refl _ _)
  have := gain x (Nat.le_refl _) (by omega)
  have := gain y (by unfold y;omega) (by omega)
  let z := y+R.s y+2
  have endp : 7^m≤z := by unfold z y at *;omega
  refine ⟨2,z-7^m,by decide,?_⟩
  rw [Nat.add_sub_of_le endp]
  exact .step step (.step (y:=z) (by rw [R.small 1 R.nontriv]) (.refl _ _))

end Classification.Seven.Early

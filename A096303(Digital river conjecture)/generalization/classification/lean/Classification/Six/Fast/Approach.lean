import Classification.Six.Fast.Upper
import Classification.Six.Fast.Hold
import Classification.Six.Fast.Close

namespace Classification.Six.Fast

variable {h i j x y I J : Nat}

theorem approach (law : Delay) (hh : 22≤h) (early : i≤2) (low : x≤5*h+3)
    (tag : Tagged 2 4 0 i x) (div : 216 ∣ J) (lo : 6^(h-1)≤J+648)
    (hi : J<6^(h-1)) : To i x J (6*J+404) (6*J+29) := by
  let C := 6^(h-1)-6^19
  have size : 6^21≤6^(h-1) := R.pow_mono (by omega : 21≤h-1)
  have mul : 216 ∣ C := Nat.dvd_sub (Nat.pow_dvd_pow 6 (by omega : 3≤h-1))
    (Nat.pow_dvd_pow 6 (by decide : 3≤19))
  let n := (J-C)/216-1
  have eq : C+(n+1)*216=J := by unfold n C at *;omega
  have family (t : Nat) (ht : t≤n) :
      Block 2 4 0 (C+t*216) 216 (6*C+t*1296) 110 1700 1325 := by
    rw [show 6*C+t*1296=6*(C+t*216) by omega]
    apply origin hh (by omega) (m:=19) (by unfold C;omega) (n:=3)
      (Nat.dvd_add mul (Nat.dvd_mul_left _ _)) (by decide) (by decide) short
  have block := concat (r:=1296) (by omega) family
  have prev := descend (r:=19) law hh (by decide) (by omega) early low tag
  have near : J+648≥C+6^19 := by unfold C;omega
  have g := extend (Z:=6*J+404) prev tag block (by change C≤_ → _;unfold C;omega)
    (by omega) (by change 6*C+6^19≤_;omega) (by omega) (by omega)
  rw [eq,show 6*C+(n*1296+1325)=6*J+29 by omega] at g
  exact g

theorem above (hh : 22≤h) (eq : I+432=6^(h-1)) (j2 : I≤j ∧ j≤I+1)
    {z : Nat} (step : y+R.s j≤z+R.s z+4) (b : z≤6*I+43) :
    y≤6*I+60 ∧ (z≤6*I+29 → y≤6*I+43) := by
  have clk := clockDigits hh eq (by omega : j-I<432)
  rw [Nat.add_sub_of_le j2.1] at clk
  by_cases below : z<6*I
  · have := inject hh (by omega : I<6^(h-1)) (by omega : 6^(h-1)≤I+6^4) below
    omega
  have d : R.s (6*I)=R.s I := by
    have e : R.s (6*I+0)=R.s I+0 := R.digit I 0 R.pos
    simpa only [Nat.add_zero] using e
  have sum := positionDigits hh eq (by omega : z-6*I<2592)
  rw [Nat.add_sub_of_le (by omega : 6*I≤z),d,digEq (z-6*I) (by omega)] at sum
  unfold dig at sum;omega

theorem nearEnd (law : Delay) (hh : 22≤h) (eq : I+432=6^(h-1))
    (early : i≤2) (low : x≤5*h+3) (tag : Tagged 2 4 0 i x)
    (p : Track 4 0 i x j y) (hj : j≤I+2) :
    y<6^h ∧ (j≤I-216 → y<6*I) ∧ (j=I+2 → y≤6*I+60) := by
  have size : 6^21≤6^(h-1) := R.pow_mono (by omega : 21≤h-1)
  have div : 216 ∣ I := (lastBoundary hh eq).align
  have pow : 6^h=6*6^(h-1) := by rw [← Nat.pow_succ',show (h-1).succ=h by omega]
  have g := approach law hh early low tag div (by omega) (by omega)
  by_cases before : j≤I-216
  · have f := approach law hh early low tag (by omega : 216 ∣ I-216) (by omega) (by omega)
    have := (f p before).1;omega
  by_cases aligned : j≤I
  · have := (g p aligned).1;omega
  obtain ⟨v,b,le,_⟩ := previous p (show j=j-1+1 by omega) (by omega)
  have head : v≤6*I+43 := by
    by_cases first : j-1=I
    · have := (g b (by omega)).2 first;omega
    obtain ⟨w,a,step,_⟩ := previous b (show j-1=I+1 by omega) (by omega)
    have := (g a (Nat.le_refl _)).2 rfl
    exact (above hh eq (by omega : I≤I ∧ I≤I+1) step (by omega)).2 this
  have := (above hh eq (by omega : I≤j-1 ∧ j-1≤I+1) le head).1;omega

end Classification.Six.Fast

import Classification.Decimal.Scale

namespace Classification.Decimal

private theorem decimalPower (t : Nat) : 10^t%9=1 := by
  obtain ⟨k,g⟩ := D.congrS (10^t)
  rw [show D.s (10^t)=1 from D.powSum t] at g
  change 10^t=1+9*k at g
  omega

private theorem nines (v : Nat) (pos : 1≤v) :
    D.s (10^(v-1)-1)+9=9*v := by
  have g : D.s (10^(v-1)-1-0)+D.s 0=9*(v-1) := D.complement (v-1) 0 (D.pow_pos _)
  rw [Nat.sub_zero,D.s_zero] at g
  omega

/-- Each sufficiently high low-digit field gives a full scale. The
    prefix consisting entirely of nines realizes the desired weight. -/
theorem scales (e l : Nat) (hl : 5≤l) (he : e≤l) :
    ∃ s : Scale, s.l=l ∧ l≤s.h ∧ ∃ τ, Gate.Placement D e s.h 2 s.d τ := by
  let W := 9*10^l
  let d := 2*W-45
  let C := 10^(10^l-1)-1
  have wide : W=9*10^l := rfl
  have big : 100000≤10^l := D.pow_mono hl
  have grow : l<10^l := D.grows l
  have change : d+45=2*W := by unfold d;omega
  have cost : D.s C+9=W := nines _ (by omega)
  have cpos : 0<C := by
    have : 10^l-1<10^(10^l-1) := D.grows _
    unfold C;omega
  have modC : C%9=0 := by
    have := decimalPower (10^l-1)
    unfold C;omega
  have modProd : (C*10^(l+5))%9=0 := by
    rw [Nat.mul_mod,modC,Nat.zero_mul,Nat.zero_mod]
  have bound : 100000*10^l≤C*10^(l+5) := by
    apply Nat.le_trans _ (Nat.le_mul_of_pos_left (10^(l+5)) cpos)
    rw [Nat.pow_add];omega
  let n := (C*10^(l+5)+378)/9
  have third : 9*n=C*10^(l+5)+378 := by unfold n;omega
  have hn : 5≤n := by omega
  have gn : 300*n+600<10^n := Reverse.growth D n hn
  have room : C*10^(l+5)+2000*W+100000<10^n := by omega
  let b := (4*10^n+68)/9
  have second : 9*b=4*10^n+68 := by
    have := decimalPower n
    unfold b;omega
  have gap : n+1<b := by omega
  have gb : 300*b+600<10^b := Reverse.growth D b (by omega)
  let a := (2*10^b+160)/9
  have first : 9*a=2*10^b+160 := by
    have := decimalPower b
    unfold a;omega
  have gap' : b+1<a := by omega
  have ga : 300*a+600<10^a := Reverse.growth D a (by omega)
  let h := (10^a+206)/9
  have height : 9*h=10^a+206 := by
    have := decimalPower a
    unfold h;omega
  have fit : a+1<h := by omega
  have gh : 300*h+600<10^h := Reverse.growth D h (by omega)
  have large : 9*h+2≤10^h := by omega
  let s : Scale := ⟨l,n,b,a,h,W,d,C,wide,height,first,second,third,cost,
    change,hl,room,gap,gap',fit,large⟩
  refine ⟨s,rfl,show l≤h by omega,?_⟩
  let τ := (10^h+1-(d+9*h+2))/9
  have := decimalPower h
  change ∃ t, Gate.Placement D e h 2 d t
  refine ⟨τ,?_,?_,?_,?_⟩
  · change 61≤10^h;omega
  · omega
  · unfold τ;omega
  change d+9*τ+9*h+2=10^h+1
  unfold τ;omega

end Classification.Decimal

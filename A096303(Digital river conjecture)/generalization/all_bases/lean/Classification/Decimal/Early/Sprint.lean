import Classification.Decimal.Early.Six
import Classification.Decimal.Early.Control
import Classification.Decimal.Early.Recover

namespace Classification.Decimal.Early
open Ascend

private theorem separate {m b N z : Nat}
    (prefixOK : ∀ q<N, D.s (b+q)=D.s b+D.s q) (lt : z<N*10^m) :
    D.s (b*10^m+z)=D.s (b*10^m)+D.s z := by
  let q := z/10^m
  let r := z%10^m
  have pos : 0<10^m := D.pow_pos _
  have hi : q<N := (Nat.div_lt_iff_lt_mul pos).mpr lt
  have low : r<10^m := Nat.mod_lt _ pos
  have eq : q*10^m+r=z := by unfold q r;rw [Nat.mul_comm,Nat.div_add_mod]
  have a : D.s ((b+q)*10^m+r)=D.s (b+q)+D.s r := D.prefixSum _ m r low
  have d : D.s (q*10^m+r)=D.s q+D.s r := D.prefixSum _ m r low
  have f : D.s (b*10^m+0)=D.s b+D.s 0 := D.prefixSum _ m _ pos
  rw [Nat.add_zero,D.s_zero,Nat.add_zero] at f
  rw [Nat.add_mul,Nat.add_assoc,eq,prefixOK q hi] at a
  rw [eq] at d
  rw [a,f,d,Nat.add_assoc]

/-- Translate the clock and position through prefixes whose digit
    sums differ by one. Each row stops before a prefix carry. -/
theorem sprint {m a b N t x : Nat} (hm : 3≤m)
    (row : (a=10 ∧ b=11 ∧ N=9) ∨ (a=20 ∧ b=30 ∧ N=70) ∨
      (a=10 ∧ b=20 ∧ N=80) ∨ (a=0 ∧ b=1 ∧ N=9))
    (time : t≤2) (top : b*10^m≤x) (ph : allowed 5 (a*10^m+t) x=true) :
    ∃ j y, j≤a*10^m+N*10^(m-1)+2 ∧ (b+N)*10^m≤y ∧ Path 5 (a*10^m+t) x j y := by
  have side : 0<N ∧ N≤80 ∧ a<100 ∧ b<100 ∧ b+N≤100 := by omega
  have clock (q : Nat) (l : q<10) : D.s (a+q)=D.s a+D.s q := by
    rw [digit (by omega),digit (by omega),digit (by omega)]
    unfold sum;omega
  have space (q : Nat) (l : q<N) : D.s (b+q)=D.s b+D.s q := by
    rw [digit (by omega),digit (by omega),digit (by omega)]
    unfold sum;omega
  have gap : D.s b=D.s a+1 := by
    rw [digit (by omega),digit (by omega)]
    unfold sum;omega
  have digitBlock (q : Nat) : D.s (q*10^m)=D.s q := by
    have eq : D.s (q*10^m+0)=D.s q+D.s 0 := D.prefixSum _ _ _ (D.pow_pos _)
    simpa only [Nat.add_zero,D.s_zero] using eq
  have price : 6+D.s (a*10^m)=5+D.s (b*10^m) := by
    rw [digitBlock,digitBlock,gap];omega
  have tag : allowed 6 t (x-b*10^m)=true := by
    have := residue (a*10^m)
    have := residue (b*10^m)
    unfold allowed at ph ⊢
    rw [decide_eq_true_eq] at ph ⊢
    omega
  have div : 100 ∣ N*10^(m-1) :=
    Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 10 (by omega : 2≤m-1)) N
  have big : 100≤10^(m-1) := D.pow_mono (by omega : 2≤m-1)
  have pos : 0<N*10^(m-1) := Nat.mul_pos side.1 (by omega)
  have recov : Recover := by intro m c C B i x;exact recover control
  obtain ⟨j,y,lim,topY,p⟩ := six recov div pos time tag
  have scale : 10^m=10*10^(m-1) := by
    rw [← Nat.pow_succ',show (m-1).succ=m by omega]
  have upper := Nat.mul_le_mul_right (10^(m-1)) side.2.1
  have room : N*10^(m-1)+2≤10*10^m := by omega
  have high : N*10^m≤y := by rw [scale,Nat.mul_left_comm];exact topY
  obtain ⟨k,z,l,h,q⟩ := Speed.translate price
    (fun _ lt => separate clock (Nat.lt_of_lt_of_le lt room)) (fun _ => separate space)
    p lim high
  rw [Nat.add_sub_of_le top] at q
  rw [Nat.add_mul]
  exact ⟨k,z,by omega,h,q⟩

private theorem nearPower {m x : Nat} (hm : 64≤m) (low : 10^m≤x+11*(m+2)) :
    ∃ t z, t≤2 ∧ 10^m≤z ∧ Path 5 0 x t z := by
  have gain (v : Nat) (lo : 10^m≤v+11*(m+2)) (hi : v<10^m) : 8*m≤D.s v := by
    let r := 10^m-1-v
    have small : r≤81*m := by unfold r;omega
    have a : D.s (10^m-1-r)+D.s r=9*m := D.complement m r (by change r<10^m;unfold r;omega)
    rw [show 10^m-1-r=v by unfold r;omega] at a
    have := Speed.shortDigits hm small
    omega
  by_cases top : 10^m≤x
  · exact ⟨0,x,by decide,top,.refl _ _⟩
  have := gain x low (by omega)
  let v := x+D.s x+5
  have one : v+D.s 0=x+D.s x+5 := by rw [D.s_zero,Nat.add_zero]
  by_cases hit : 10^m≤v
  · exact ⟨1,v,by decide,hit,.step one (.refl _ _)⟩
  have := gain v (by omega) (by omega)
  exact ⟨2,v+D.s v+4,by decide,by omega,.step one
    (.step (by rw [show D.s (0+1)=1 from D.small 1 (by decide)]) (.refl _ _))⟩

theorem climb {m x : Nat} (hm : 64≤m) (low : 10^m≤x+11*(m+2)) (ph : allowed 5 0 x=true) :
    ∃ j y, j≤10^m ∧ 10*10^m≤y ∧ Path 5 0 x j y := by
  obtain ⟨t,z,time,top,p⟩ := nearPower hm low
  obtain ⟨j,y,lim,high,q⟩ := sprint (a:=0) (b:=1) (N:=9) (x:=z)
    (by omega : 3≤m) (by decide) time (by rw [Nat.one_mul];exact top)
    (by rw [Nat.zero_mul,Nat.zero_add];exact p.phase ph)
  rw [Nat.zero_mul,Nat.zero_add] at lim q
  have big : 100≤10^(m-1) := D.pow_mono (by omega : 2≤m-1)
  have scale : 10^m=10*10^(m-1) := by
    rw [← Nat.pow_succ',show (m-1).succ=m by omega]
  exact ⟨j,y,by omega,high,p.trans q⟩

end Classification.Decimal.Early

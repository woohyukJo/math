import Classification.Decimal.Grid.Defs

namespace Classification.Decimal.Grid
open Envelope

theorem spaceDigits (k X : Nat) : D.s (space k X)=D.s X := by
  have eq : D.s (X*10^(k+4)+0)=D.s X+D.s 0 := D.prefixSum _ _ _ (D.pow_pos _)
  rw [Nat.add_zero,D.s_zero,Nat.add_zero] at eq
  exact eq

theorem below {k X z : Nat} (lim : X≤10^5) (hz : z<space k X) :
    D.s z≤9*(k+9) := by
  have top : space k X≤10^(k+9) := by
    have t := Nat.mul_le_mul_right (10^(k+4)) lim
    rw [← Nat.pow_add,show 5+(k+4)=k+9 by omega] at t
    exact t
  exact D.lowDigits (k+9) _ (Nat.lt_of_lt_of_le hz top)

theorem heavy {Y Z U q c : Nat}
    (cost : D.s Y+c≤D.s Z+2 ∧ ∀ t, Z<t → t<U → D.s Y+c≤D.s t+1)
    (lo : Z*10^12+1≤q) (hi : q<U*10^12) : D.s Y+c≤D.s q+1 := by
  have e : D.s q=D.s (q/10^12)+D.s (q%10^12) := D.splitDigit q 12
  by_cases h : q/10^12=Z
  · have := D.s_pos (q%10^12) (by omega)
    rw [h] at e;have := cost.1;omega
  have := cost.2 (q/10^12) (by omega) (by omega)
  omega

/-- After the first clock prefix, each remaining prefix reduces
    the effective coefficient to at most one. -/
theorem wait {k Y Z U i j x y c : Nat} (hk : 80≤k) (hc : 2≤c ∧ c≤5)
    (lim : Y≤10^5) (gap : Z<U)
    (cost : D.s Y+c≤D.s Z+2 ∧ ∀ t, Z<t → t<U → D.s Y+c≤D.s t+1)
    (lo : time k Z+slack k≤i) (hi : j≤time k U)
    (small : x≤space k Y) (tag : Tagged c 0 i x) (p : Track c 0 i x j y) :
    y≤space k Y+pad k c := by
  let L := 10^(k-9)
  let B := Z*10^12+1
  let n := U*10^12-B-1
  let u := (k-20)/2
  have size : 3≤u ∧ 2*u+10≤k-9 ∧ k≤2*u+21 := by unfold u;omega
  have big : 300*u+600<10^u := Reverse.growth D _ (by omega)
  have cap : 9*(k+9)+c≤10^u := by omega
  have room : B<U*10^12 := by unfold B;omega
  have eq (t : Nat) : time k t=t*10^12*L := by
    unfold time L;rw [Nat.mul_assoc,← Nat.pow_add,show 12+(k-9)=k+3 by omega]
  have start : time k Z+slack k=B*L := by unfold B;rw [eq,Nat.succ_mul];rfl
  have stop : time k U=B*L+(n+1)*L := by
    rw [← Nat.add_mul,show B+(n+1)=U*10^12 by unfold n;omega,eq]
  have blocks (t : Nat) (ht : t≤n) :
      Block c 0 (B*L+t*L) L (space k Y+t*0) (10^u) (2*10^(u+4)) (10^u) := by
    rw [Nat.mul_zero,Nat.add_zero,← Nat.add_mul]
    have digits := heavy cost (by unfold B;omega : Z*10^12+1≤B+t) (by unfold n at ht;omega)
    apply translate (n:=k-9) (c':=1) (d':=D.s (B+t)+1-(D.s Y+c)) _ _
      (longFloor weak size.1 size.2.1 _)
    · rw [spaceDigits];omega
    intro v hv
    rw [Nat.add_assoc v]
    have bound := Nat.le_trans (Nat.add_le_add_right (below lim hv) c) cap
    exact Nat.le_trans (Nat.add_le_add (Nat.le_of_lt hv) bound) (Nat.le_add_right _ _)
  have b := concat (R:=0) (by omega) blocks
  rw [Nat.mul_zero,Nat.zero_add,Nat.zero_add] at b
  rw [start] at lo
  rw [stop] at hi
  have v := (b lo hi (Nat.le_trans small (Nat.le_add_right _ _)) tag p).1
  have : 2*10^(u+4)<pad k c := D.double (by unfold u;omega : u+4<k-(4*c+1))
  omega

end Classification.Decimal.Grid

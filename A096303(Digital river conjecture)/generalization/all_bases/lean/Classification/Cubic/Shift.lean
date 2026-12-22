import Classification.OctalOne

namespace Classification.Octal.Cubic
open Envelope

private theorem spaceDigits (k X : Nat) : O.s (Grid.space k X)=O.s X := by
  have eq : O.s (X*8^(k+4)+0)=O.s X+O.s 0 := O.prefixSum _ _ _ (O.pow_pos _)
  rw [Nat.add_zero,O.s_zero,Nat.add_zero] at eq
  exact eq

private theorem below {k X z : Nat} (lim : X≤4096) (hz : z<Grid.space k X) :
    O.s z≤7*(k+8) := by
  have top : Grid.space k X≤8^(k+8) := by
    have t := Nat.mul_le_mul_right (8^(k+4)) (show X≤8^4 from lim)
    rw [← Nat.pow_add,show 4+(k+4)=k+8 by omega] at t
    exact t
  exact O.lowDigits (k+8) _ (Nat.lt_of_lt_of_le hz top)

/-- One extra clock digit reduces the effective coefficient to two
    on this whole word. -/
theorem shift {k X V i j x y : Nat} (hk : 80≤k) (lim : X<4096)
    (balance : O.s V=O.s X+1) (lo : V*8^(k+4)≤i)
    (hi : j≤(V+1)*8^(k+4)) (small : x≤X*8^(k+4)+8^(k-13))
    (tag : Tagged 1 3 0 i x) (p : Track 3 0 i x j y) :
    y≤(X+1)*8^(k+4)+8^(k-13) := by
  have cap : Bound 1 2 0 (8^(k+4)) (8^(k-13))
      (8^(k+4)+8^(k-13)) (8^(k+4)+8^(k-13)) := by
    rw [show k-13=k+4-17 by omega]
    exact Grid.onePower (a:=1) (.inl rfl) (by omega : 72≤k+4)
  have block : Block 1 3 0 (V*8^(k+4)) (8^(k+4)) (Grid.space k X) (8^(k-13))
      (8^(k+4)+8^(k-13)) (8^(k+4)+8^(k-13)) := by
    apply translate _ _ cap
    · rw [spaceDigits];omega
    intro z hz
    have := below (Nat.le_of_lt lim) hz
    have : 300*(k-13)+600<8^(k-13) := Reverse.growth O _ (by omega)
    omega
  rw [Nat.succ_mul V] at hi
  rw [Nat.succ_mul X,Nat.add_assoc]
  exact (block lo hi small tag p).1

private theorem heavy {Y Z U q : Nat}
    (cost : O.s Y+2≤O.s Z ∧ ∀ t, Z<t → t<U → O.s Y+3≤O.s t)
    (lo : Z*8^12+1≤q) (hi : q<U*8^12) : O.s Y+3≤O.s q := by
  have e : O.s q=O.s (q/8^12)+O.s (q%8^12) := O.splitDigit q 12
  by_cases h : q/8^12=Z
  · have := O.s_pos (q%8^12) (by omega)
    rw [h] at e;have := cost.1;omega
  have := cost.2 (q/8^12) (by omega) (by omega)
  omega

/-- Once every remaining clock prefix pays at least three digits
    beyond the position prefix, the excess obeys the zero-cost floor. -/
theorem wait {k Y Z U i j x y : Nat} (hk : 80≤k) (lim : Y≤4096) (gap : Z<U)
    (cost : O.s Y+2≤O.s Z ∧ ∀ t, Z<t → t<U → O.s Y+3≤O.s t)
    (lo : Grid.time k Z+Grid.slack k≤i) (hi : j≤Grid.time k U)
    (small : x≤Grid.space k Y) (tag : Tagged 1 3 0 i x) (p : Track 3 0 i x j y) :
    y≤Grid.space k Y+8^(k-13) := by
  let L := 8^(k-9)
  let B := Z*8^12+1
  let n := U*8^12-B-1
  let u := (k-20)/2
  have size : 3≤u ∧ 2*u+10≤k-9 ∧ k≤2*u+21 := by unfold u;omega
  have big : 300*u+600<8^u := Reverse.growth O _ (by omega)
  have room : B<U*8^12 := by unfold B;omega
  have eq (t : Nat) : Grid.time k t=t*8^12*L := by
    unfold Grid.time L;rw [Nat.mul_assoc,← Nat.pow_add,show 12+(k-9)=k+3 by omega]
  have start : Grid.time k Z+Grid.slack k=B*L := by unfold B;rw [eq,Nat.succ_mul];rfl
  have stop : Grid.time k U=B*L+(n+1)*L := by
    rw [← Nat.add_mul,show B+(n+1)=U*8^12 by unfold n;omega,eq]
  have blocks (t : Nat) (ht : t≤n) :
      Block 1 3 0 (B*L+t*L) L (Grid.space k Y+t*0) (8^u) (2*8^(u+4)) (8^u) := by
    rw [Nat.mul_zero,Nat.add_zero,← Nat.add_mul]
    have digits := heavy cost (by unfold B;omega : Z*8^12+1≤B+t) (by unfold n at ht;omega)
    apply translate (n:=k-9) (c':=0) (d':=O.s (B+t)-(O.s Y+3)) _ _
      (longFloor (a:=1) (.inl rfl) size.1 size.2.1 _)
    · rw [spaceDigits];omega
    intro v hv
    have := below lim hv
    omega
  have b := concat (R:=0) (by omega) blocks
  rw [Nat.mul_zero,Nat.zero_add,Nat.zero_add] at b
  rw [start] at lo
  rw [stop] at hi
  have v := (b lo hi (Nat.le_trans small (Nat.le_add_right _ _)) tag p).1
  have : 2*8^(u+4)<8^(k-13) := O.double (by unfold u;omega : u+4<k-13)
  omega

end Classification.Octal.Cubic

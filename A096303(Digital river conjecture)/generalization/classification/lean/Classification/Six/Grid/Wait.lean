import Classification.Six.Grid.Defs
import Classification.Six.Late

namespace Classification.Six.Grid

theorem spaceDigits (k X : Nat) : R.s (space k X)=R.s X := by
  have eq : R.s (X*6^(k+4)+0)=R.s X+R.s 0 := R.prefixSum _ _ _ (R.pow_pos _)
  rw [Nat.add_zero,R.s_zero,Nat.add_zero] at eq
  exact eq

theorem below {k X z : Nat} (lim : X≤6^5) (hz : z<space k X) :
    R.s z≤5*(k+9) := by
  have top : space k X≤6^(k+9) := by
    have t := Nat.mul_le_mul_right (6^(k+4)) lim
    rw [← Nat.pow_add,show 5+(k+4)=k+9 by omega] at t
    exact t
  exact R.lowDigits (k+9) _ (Nat.lt_of_lt_of_le hz top)

theorem heavy {Y Z U q : Nat}
    (cost : R.s Y+3≤R.s Z+2 ∧ ∀ t, Z<t → t<U → R.s Y+3≤R.s t+1)
    (lo : Z*6^12+1≤q) (hi : q<U*6^12) : R.s Y+3≤R.s q+1 := by
  have e : R.s q=R.s (q/6^12)+R.s (q%6^12) := R.splitDigit q 12
  by_cases h : q/6^12=Z
  · have := R.s_pos (q%6^12) (by omega)
    rw [h] at e;have := cost.1;omega
  have := cost.2 (q/6^12) (by omega) (by omega)
  omega

/-- After the first clock prefix, each remaining prefix reduces
    the effective coefficient to at most one. -/
theorem wait {k Y Z U i j x y : Nat} (hk : 80≤k)
    (lim : Y≤6^5) (gap : Z<U)
    (cost : R.s Y+3≤R.s Z+2 ∧ ∀ t, Z<t → t<U → R.s Y+3≤R.s t+1)
    (lo : time k Z+slack k≤i) (hi : j≤time k U)
    (small : x≤space k Y) (tag : Tagged 2 3 0 i x) (p : Track 3 0 i x j y) :
    y≤space k Y+pad k := by
  let L := 6^(k-9)
  let B := Z*6^12+1
  let n := U*6^12-B-1
  let u := k/4
  have fit := heightFit u
  have size : 2≤u ∧ 2*height u+1≤k-9 ∧ k≤4*u+3 := by unfold u at *;omega
  have big : 300*u+600<6^u := Reverse.growth R _ (by omega)
  have cap : 5*(k+9)+3≤6^u := by omega
  have room : B<U*6^12 := by unfold B;omega
  have eq (t : Nat) : time k t=t*6^12*L := by
    unfold time L;rw [Nat.mul_assoc,← Nat.pow_add,show 12+(k-9)=k+3 by omega]
  have start : time k Z+slack k=B*L := by unfold B;rw [eq,Nat.succ_mul];rfl
  have stop : time k U=B*L+(n+1)*L := by
    rw [← Nat.add_mul,show B+(n+1)=U*6^12 by unfold n;omega,eq]
  have blocks (t : Nat) (ht : t≤n) :
      Block 2 3 0 (B*L+t*L) L (space k Y+t*0) (6^u) (2*6^(height u)) (6^u) := by
    rw [Nat.mul_zero,Nat.add_zero,← Nat.add_mul]
    have digits := heavy cost (by unfold B;omega : Z*6^12+1≤B+t) (by unfold n at ht;omega)
    apply translate (n:=k-9) (c':=1) (d':=R.s (B+t)+1-(R.s Y+3)) (by omega) _ _
      (longFloor (by unfold Kind;decide : Kind 2 1) size.1 size.2.1 _)
    · rw [spaceDigits];omega
    intro v hv
    rw [Nat.add_assoc v]
    have bound := Nat.le_trans (Nat.add_le_add_right (below lim hv) 3) cap
    exact Nat.le_trans (Nat.add_le_add (Nat.le_of_lt hv) bound) (Nat.le_add_right _ _)
  have b := concat (r:=0) (by omega) blocks
  rw [Nat.mul_zero,Nat.zero_add,Nat.zero_add] at b
  rw [start] at lo
  rw [stop] at hi
  have v := (b lo hi (Nat.le_trans small (Nat.le_add_right _ _)) tag p).1
  have : 2*6^(height u)<pad k := R.double (by unfold u at *;omega : height u<k-10)
  omega

end Classification.Six.Grid

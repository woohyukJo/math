import Classification.Gate

namespace Classification.Gate

open ZeroCycle.Short
variable (R : Radix)
local notation "b" => R.b
local notation "D" => R.D

/-- Drift d immediately after a carry, and coefficient a on the last
    block before the carry. -/
structure Placement (e h a d τ : Nat) : Prop where
  large : 61≤b^h
  lower : e<d
  tail : 0<τ
  balance : d+D*τ+D*h+a=b^h+1

theorem before (r τ j : Nat) (ht : 0<τ) (hj : j≤4) :
    R.s (R.ones (r+1)*b^τ-1-j)+j=r+D*τ := by
  have small : j<b := by have := R.large;omega
  have big : j<b^τ := Nat.lt_of_lt_of_le small (by
    simpa only [Nat.pow_one] using R.pow_mono (show 1≤τ from ht))
  have id : R.ones (r+1)*b^τ-1-j=(b*R.ones r)*b^τ+(b^τ-1-j) := by
    rw [Radix.ones,Nat.succ_mul];omega
  have w := R.complement τ j big
  rw [R.small j small] at w
  have f : R.s (b*R.ones r)=r := by
    simpa only [Nat.add_zero,(R.onesSpec r).1] using R.digit (R.ones r) 0 R.pos
  rw [id,R.prefixSum _ _ _ (by omega),f]
  omega

/-- The four input blocks have coefficients a+3, a+2, a+1, a.
    Index 4 is the extra preliminary block controlling their input. -/
theorem place {n e h a d τ : Nat} (hn : n≤h) (spec : Placement R e h a d τ) :
    ∃ M, 5≤M ∧ Band R e n (M-4) (h+h) (b^h+D*h) ∧
      e+R.s (M+1)=d ∧
      ∀ j≤4, e+R.s (M-j)+D*h+(a+j)=b^h := by
  obtain ⟨large,lower,tail,bal⟩ := spec
  let r := d-e-1
  let N := R.ones (r+1)
  let M := N*b^τ-1
  obtain ⟨weight,sm,lo⟩ := R.onesSpec (r+1)
  have nb : 0<N := by unfold N;omega
  have bt : b≤b^τ := by simpa only [Nat.pow_one] using R.pow_mono (show 1≤τ from tail)
  have one := Nat.le_mul_of_pos_left (b^τ) nb
  have mb : 5≤M := by have := R.large;unfold M;omega
  have coeff (j : Nat) (hj : j≤4) : e+R.s (M-j)+D*h+(a+j)=b^h := by
    have eq : R.s (M-j)+j=r+D*τ := before R r τ j tail hj
    unfold r at *;omega
  refine ⟨M,mb,⟨?_,?_,?_⟩,?_,coeff⟩
  · have := R.grows (h+h)
    have := Nat.le_mul_of_pos_left (b^(h+h)) (show 0<M-4 by omega)
    omega
  · intro i hi
    have lim : M-4≤b^(r+1+τ) := by
      rw [Nat.pow_add]
      have := Nat.mul_le_mul_right (b^τ) (show N≤b^(r+1) from Nat.le_of_lt sm)
      unfold M;omega
    have small := Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_right _ lim)
    rw [← Nat.pow_add] at small
    have u := R.lowDigits _ i small
    have bound : r+1+τ+(h+h)≤4*b^h := by
      have := Nat.le_mul_of_pos_left τ R.dPos
      have := R.grows h
      unfold r;omega
    have t := Nat.mul_le_mul R.maxD bound
    have sq := Nat.mul_le_mul_right (b^h) large
    rw [Nat.pow_add]
    omega
  · have := coeff 4 (by decide)
    rw [Nat.mul_add];omega
  · rw [show M+1=N*b^τ by unfold M;omega]
    have dig : R.s (N*b^τ)=R.s N := by
      simpa only [Nat.add_zero,R.s_zero] using R.prefixSum N τ 0 (R.pow_pos _)
    rw [dig,show R.s N=r+1 from weight];unfold r;omega

end Classification.Gate

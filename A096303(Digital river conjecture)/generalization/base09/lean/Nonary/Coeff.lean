import Nonary.Average
import Nonary.Pivot
namespace Nonary

theorem ds_le {u x : Nat} (hu : 1 ≤ u) (hx : x ≤ 9^u) : s x ≤ 8*u := by
  by_cases h : x=9^u
  · rw [h,powSum];omega
  exact s_le_of_lt_pow _ _ (by omega)

theorem boostFlexible {J b H u v' : Nat} (hupos : 1 ≤ u) (hb : b ≤ 15) (hr : 12*u+b+1 ≤ 8*J) (hu : J ≤ v')
    (hv' : 8*v'+b+2 < 9^(v'-J)) (h : Comparison b H (9^u)) :
    Comparison (b+1) H (9^v') := by
  obtain ⟨f,hf⟩ := h
  let Q := 9^u

  let N := 9^J
  let credit := fun j => if j ≤ Q then Q+cost j-(4*u+1)*j else 0
  have creditMax (j : Nat) : credit j ≤ Q := by
    unfold credit
    split
    next h =>
      have a := average u j h
      rw [Nat.add_mul,Nat.one_mul]
      omega
    exact Nat.zero_le _
  let w := fun j => credit (N-j)
  let v := fun j => max (f j) (w j)
  let g := fun i => if i < N then Q+(N-i)*(8*v'+b+1) else v (i%N)
  have hq : Q ≤ N := Nat.pow_le_pow_right (by decide) (by omega)
  have hn : 0 < N := Nat.pow_pos (by decide)
  have hv (j : Nat) (hj : j < N) : H ≤ v j ∧ v j ≤ Q := by
    have := hf j
    have b := creditMax (N-j)
    unfold v w
    unfold Q at *
    omega
  have bound (i : Nat) : g i ≤ Q+(N-i)*(8*v'+b+1) := by
    have := hv (i%N) (Nat.mod_lt _ hn)
    unfold g
    split <;> omega
  have top (i : Nat) : g i < 9^v' := by
    have ht := hv'
    have t := Nat.mul_lt_mul_of_pos_left ht hn
    rw [show 8*v'+b+2=8*v'+b+1+1 by omega,Nat.mul_add N _ 1,Nat.mul_one] at t
    have m : N*9^(v'-J) = 9^v' := by
      unfold N
      rw [← Nat.pow_add,Nat.add_sub_of_le hu]
    have a := Nat.mul_le_mul_right (8*v'+b+1) (Nat.sub_le N i)
    have := bound i
    omega
  refine ⟨g,fun i => ⟨?_,Nat.le_of_lt (top i),?_⟩⟩
  · have := hv (i%N) (Nat.mod_lt _ hn)
    unfold g
    split <;> omega
  intro x hx
  by_cases hi : i < N
  · have a := bound (i+1)
    have t := s_le_of_lt_pow v' x (Nat.lt_of_le_of_lt hx (top _))
    unfold F g
    rw [if_pos hi,show N-i=N-(i+1)+1 by omega,Nat.succ_mul]
    omega
  unfold g at hx ⊢
  rw [if_neg (by omega : ¬i+1<N)] at hx
  rw [if_neg hi]
  have hs := cost_mod (p := J) (i := i) (by omega)
  change 1+s (i%N) ≤ s i at hs
  have q : x ≤ Q := Nat.le_trans hx (hv _ (Nat.mod_lt _ hn)).2
  have l := Nat.mod_lt i hn
  have reset (t : Nat) (eq : t=N-1-i%N) (ht : x ≤ credit t) (pos : 0 < x)
      (new : credit (t+1) ≤ w (i%N)) :
      F x+b+1 ≤ v (i%N)+s i := by
    have lo := ds_le hupos q
    have d := s_compl J (i%N) l
    change s (N-1-i%N)+s (i%N)=8*J at d
    rw [← eq] at d
    have m : t < Q := by
      unfold credit at ht
      split at ht
      next r =>
        have a := average u t r
        rw [Nat.add_mul,Nat.one_mul] at ht
        omega
      omega
    have f : credit (t+1) ≤ v (i%N) := Nat.le_trans new (Nat.le_max_right _ _)
    unfold credit at ht f
    rw [if_pos (by omega : t ≤ Q)] at ht
    rw [if_pos (by omega : t+1 ≤ Q),cost,Nat.mul_succ] at f

    unfold F
    omega
  by_cases last : i%N+1=N
  · have e : credit 0=Q := by simp [credit,cost]
    have t : credit 1 ≤ w (i%N) := by
      unfold w
      rw [show N-i%N=1 by omega]
      exact Nat.le_refl _
    by_cases pos : 0<x
    · exact reset 0 (by omega) (by omega) pos t
    rw [show x=0 by omega,show F 0=0 by simp [F,s_zero]]
    have d := s_compl J (i%N) l
    rw [show 9^J-1-i%N=0 by change N-1-i%N=0;omega,s_zero] at d

    omega
  have eq : (i+1)%N = i%N+1 := by
    rw [← Nat.mod_add_mod,Nat.mod_eq_of_lt (by omega : i%N+1<N)]
  rw [eq] at hx
  by_cases hsmall : x ≤ f (i%N+1)
  · have := (hf (i%N)).2.2 _ hsmall
    unfold v
    omega
  have h : x ≤ w (i%N+1) := by unfold v at hx;omega
  refine reset (N-(i%N+1)) (by omega) h (by omega) ?_
  rw [show N-(i%N+1)+1=N-i%N by omega]
  exact Nat.le_refl _
theorem boost {b H u v' : Nat} (hupos : 1 ≤ u) (hb : b ≤ 8) (hu : (3*u)/2+2 ≤ v')
    (hv' : 8*v'+10 < 9^(v'-((3*u)/2+2))) (h : Comparison b H (9^u)) :
    Comparison (b+1) H (9^v') := by
  exact boostFlexible (J := (3*u)/2+2) hupos (by omega) (by omega) hu (by omega) h
end Nonary

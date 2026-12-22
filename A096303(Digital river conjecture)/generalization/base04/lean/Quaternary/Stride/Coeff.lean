import Quaternary.Stride.Rev
namespace Quaternary.Stride

theorem boost {b H u v' : Nat} (hb : b ≤ 5) (up : 1≤u) (hu : 2*u+4 ≤ v')
    (hv' : 3*v'+7 < 2*4^(v'-(2*u+4))) (h : Comparison b H (4^u)) :
    Comparison (b+1) H (4^v') := by
  obtain ⟨f,hf⟩ := h
  let Q := 4^u
  let J := 2*u+4
  let N := L J
  have hj : 1≤J := by unfold J;omega
  have two : 2*N=4^J := twice hj
  let w := fun j => Q+j+1-N
  let v := fun j => max (f j) (w j)
  let g := fun i => if i < N then Q+(N-i)*(3*v'+6) else v (i%N)
  have hq : Q ≤ N := by have d : 4^(u+1)≤4^J := Nat.pow_le_pow_right (by decide) (by unfold J;omega);rw [Nat.pow_succ] at d;unfold Q;omega
  have hn : 0 < N := lenPos hj
  have hv (j : Nat) (hj : j < N) : H ≤ v j ∧ v j ≤ Q := by
    have := hf j
    unfold v w
    change H ≤ _ ∧ _ ≤ 4^u
    unfold Q
    omega
  have bound (i : Nat) : g i ≤ Q+(N-i)*(3*v'+6) := by
    have := hv (i%N) (Nat.mod_lt _ hn)
    unfold g
    split <;> omega
  have top (i : Nat) : g i < 4^v' := by
    have ht := hv'
    have t := Nat.mul_lt_mul_of_pos_left ht hn
    rw [show 3*v'+7=3*v'+6+1 by omega,Nat.mul_add N _ 1,Nat.mul_one] at t
    have m : N*(2*4^(v'-(2*u+4))) = 4^v' := by
      rw [← Nat.mul_assoc,Nat.mul_comm N 2,two,← Nat.pow_add,Nat.add_sub_of_le hu]
    have a := Nat.mul_le_mul_right (3*v'+6) (Nat.sub_le N i)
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
  have hs := cost_mod (p := J) (i := i) hj (by omega)
  change 1+rho (i%N) ≤ rho i at hs
  have q : x ≤ Q := Nat.le_trans hx (hv _ (Nat.mod_lt _ hn)).2
  have l := Nat.mod_lt i hn
  have reset (hh : N-1-i%N ≤ Q) : F x+b+1 ≤ w (i%N)+rho i ∨ x > w (i%N)+1 := by
    have := grows u
    have c := comp hj l
    have e : rho (N-1-i%N) ≤ 3*u+1 := by
      by_cases z : N-1-i%N<4^u
      · exact rhoSmall _ _ z
      rw [show N-1-i%N=4^u by unfold Q at *;omega,rho]
      have g := s_prefix 2 u 0 (Nat.pow_pos (by decide))
      rw [Nat.add_zero,small 2 (by decide),s_zero] at g
      omega
    have d := s_le_of_lt_pow (u+1) x (by rw [Nat.pow_succ]; unfold Q at *; omega)
    change rho (N-1-i%N)+rho (i%N)=3*J-1 at c
    unfold J at c
    unfold F
    omega
  by_cases last : i%N+1=N
  · have t := reset (by omega)
    unfold v w at *
    omega
  have eq : (i+1)%N = i%N+1 := by
    rw [← Nat.mod_add_mod,Nat.mod_eq_of_lt (by omega : i%N+1<N)]
  rw [eq] at hx
  by_cases hsmall : x ≤ f (i%N+1)
  · have := (hf (i%N)).2.2 _ hsmall
    unfold v
    omega
  unfold v w at hx
  have t := reset (by omega)
  unfold v w at *
  omega
end Quaternary.Stride

import Quaternary.Size
namespace Quaternary.Ordinary

theorem boostSeven {b H u v' : Nat} (hb : b ≤ 6) (hu : 2*u+6 ≤ v')
    (hv' : 3*v'+8 < 4^(v'-(2*u+6))) (h : Comparison b H (4^u)) :
    Comparison (b+1) H (4^v') := by
  obtain ⟨f,hf⟩ := h
  let Q := 4^u
  let J := 2*u+6
  let N := 4^J
  let w := fun j => Q+j+1-N
  let v := fun j => max (f j) (w j)
  let g := fun i => if i < N then Q+(N-i)*(3*v'+7) else v (i%N)
  have hq : Q ≤ N := Nat.pow_le_pow_right (by decide) (by unfold J; omega)
  have hn : 0 < N := Nat.pow_pos (by decide)
  have hv (j : Nat) (hj : j < N) : H ≤ v j ∧ v j ≤ Q := by
    have := hf j
    unfold v w
    change H ≤ _ ∧ _ ≤ 4^u
    unfold Q
    omega
  have bound (i : Nat) : g i ≤ Q+(N-i)*(3*v'+7) := by
    have := hv (i%N) (Nat.mod_lt _ hn)
    unfold g
    split <;> omega
  have top (i : Nat) : g i < 4^v' := by
    have ht := hv'
    have t := Nat.mul_lt_mul_of_pos_left ht hn
    rw [show 3*v'+8=3*v'+7+1 by omega,Nat.mul_add N _ 1,Nat.mul_one] at t
    have m : N*4^(v'-(2*u+6)) = 4^v' := by
      unfold N J
      rw [← Nat.pow_add,Nat.add_sub_of_le hu]
    have a := Nat.mul_le_mul_right (3*v'+7) (Nat.sub_le N i)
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
  have reset (hh : N-1-i%N ≤ Q) : F x+b+1 ≤ w (i%N)+s i ∨ x > w (i%N)+1 := by
    have := grows u
    have c := s_compl J (i%N) l
    have e := s_le_of_lt_pow (u+1) (N-1-i%N) (by rw [Nat.pow_succ]; unfold Q at *; omega)
    have d := s_le_of_lt_pow (u+1) x (by rw [Nat.pow_succ]; unfold Q at *; omega)
    change s (N-1-i%N)+s (i%N)=3*J at c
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

theorem seventh (a : Nat) (ha : 4^40 ≤ a) :
    ∃ Q, 2*Q≤4^a ∧ Comparison 7 (3*a+6) Q := by
  have t := boostBig (by decide : 2 ≤ 5) (by omega) (tight _ ha)
  have b := boostBig (by decide : 3 ≤ 5) (by omega) t
  have c := boostBig (by decide : 4 ≤ 5) (by omega) b
  have d := boostBig (by decide : 5 ≤ 5) (by omega) c
  let u := 4*(4*(4*(4*(a/8192))))
  have r := linear u (by unfold u;omega)
  have s := powMono (a:=u) (b:=4*u-(2*u+6)) (by unfold u;omega)
  have f := boostSeven (v':=4*u) (by decide) (by unfold u;omega) (by change 3*(4*u)+8 < 4^(4*u-(2*u+6));omega) d
  have l := powMono (a:=4*u+1) (b:=a) (by unfold u;omega)
  rw [Nat.pow_succ] at l
  exact ⟨_,by omega,f⟩
end Quaternary.Ordinary

import Ternary.Tables
namespace Ternary

theorem powSum (a : Nat) : s (3^a) = 1 := by
  simpa [small 1 (by decide),s_zero] using s_prefix 1 a 0 (Nat.pow_pos (by decide))

theorem liftRev (a H J Q : Nat) (hh : H ≤ 3^a) (hq : Q < 3^a)
    (hj : a ≤ J) (hj' : 6 ≤ J) (hs : Q+2 ≤ 2*J)
    (h : Rev (2*a) Q) : Rev H (3^(J+J)) := by
  obtain ⟨f,hf⟩ := h
  let B := 3^a
  let N := 3^J
  let g := fun i => if i < N then B+Q+(N-i)*(4*J+1) else B+f (i%N)
  have bn : B ≤ N := Nat.pow_le_pow_right (by decide) hj
  have npos : 0 < N := Nat.pow_pos (by decide)
  have ub (i : Nat) : g i ≤ B+Q+(N-i)*(4*J+1) := by
    unfold g
    split
    · omega
    have := (hf (i%N)).2.1
    omega
  have top (i : Nat) : g i < 3^(J+J) := by
    have ht : 4*J+3 < N := by have := linear J hj'; unfold N; omega
    have t := Nat.mul_lt_mul_of_pos_left ht npos
    have b := Nat.mul_le_mul_right (4*J+1) (Nat.sub_le N i)
    rw [show 4*J+3=4*J+1+2 by omega,Nat.mul_add N _ 2] at t
    rw [Nat.pow_add]
    have := ub i
    change g i < N*N
    unfold B at *
    omega
  refine ⟨g,fun i => ⟨?_,Nat.le_of_lt (top i),?_⟩⟩
  · unfold g B
    split <;> omega
  intro x hx
  unfold F
  by_cases hi : i < N
  · have sub := ub (i+1)
    have b := s_le_of_lt_pow (J+J) x (Nat.lt_of_le_of_lt hx (top _))
    unfold g
    rw [if_pos hi,show N-i=N-(i+1)+1 by omega,Nat.succ_mul]
    omega
  have c := cost_mod (p := J) (i := i) (by omega)
  change 1+s (i%N) ≤ s i at c
  unfold g at hx ⊢
  rw [if_neg hi]
  rw [if_neg (by omega : ¬i+1<N)] at hx
  have lower := (hf (i%N)).1
  by_cases hxb : x < B
  · have := s_le_of_lt_pow a x hxb
    omega
  let z := x-B
  have zq : z ≤ Q := by have := (hf ((i+1)%N)).2.1; unfold z; omega
  have eq : s x = 1+s z := by
    have t := s_prefix 1 a z (by omega)
    rw [Nat.one_mul,small 1 (by decide),show 3^a+z=x by unfold z B at *; omega] at t
    exact t
  by_cases last : i%N+1=N
  · have t := s_compl J 0 npos
    rw [Nat.sub_zero,s_zero,show 3^J-1=i%N by change N-1=i%N; omega] at t
    have := s_le_of_lt_pow a z (by omega)
    unfold z at *
    omega
  have b : (i+1)%N = i%N+1 := by
    have := Nat.mod_lt i npos
    rw [← Nat.mod_add_mod,Nat.mod_eq_of_lt (by omega : i%N+1<N)]
  rw [b] at hx
  have t := (hf (i%N)).2.2 z (by unfold z; omega)
  unfold F z at t
  unfold z at eq
  omega

theorem revMono {X Y A B : Nat} (h : Rev A B) (x : X ≤ A) (y : B ≤ Y) : Rev X Y := by
  obtain ⟨f,hf⟩ := h
  exact ⟨f,fun i => ⟨Nat.le_trans x (hf i).1,Nat.le_trans (hf i).2.1 y,(hf i).2.2⟩⟩

theorem exponent (n : Nat) (hn : 0 < n) : ∃ m, 3^m ≤ n ∧ n < 3^(m+1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 3
    · exact ⟨0,by omega,h⟩
    obtain ⟨m,b,c⟩ := ih (n/3) (by omega) (by omega)
    refine ⟨m+1,?_,?_⟩
    · rw [Nat.pow_succ]; omega
    · rw [Nat.pow_succ _ (m+1)]; omega

set_option exponentiation.threshold 2800 in
theorem bigRev (H : Nat) (hh : 512 ≤ H) : Rev H (3^(H/4)) := by
  induction H using Nat.strongRecOn with
  | ind H ih =>
    obtain ⟨m,b,c⟩ := exponent H (by omega)
    by_cases sm : m < 12
    · have t := liftRev 12 H 64 115
        (Nat.le_trans (Nat.le_of_lt c) (Nat.pow_le_pow_right (by decide) sm))
        (by decide) (by decide) (by decide) (by decide)
        (revMono rev24 (by decide) (by decide))
      exact revMono t (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
    have l := linear m (by omega)
    by_cases md : 2*(m+1) ≤ 512
    · have hbig : 3^12 ≤ 3^m := Nat.pow_le_pow_right (by decide) (by omega)
      have t := liftRev (m+1) H 1400 1395 (by omega) (by omega) (by omega)
        (by decide) (by decide) (revMono rev512 md (by decide))
      exact revMono t (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
    let u := 2*(m+1)/4
    have u1 : 6 ≤ u := by unfold u; omega
    have aux := linear u u1
    have a : m+1 ≤ 3^u := by unfold u at *; omega
    have d : 3^(u+2) ≤ 3^m := Nat.pow_le_pow_right (by decide) (by unfold u; omega)
    rw [Nat.pow_add] at d
    have t := liftRev (m+1) H (3^u) (3^u) (by omega) (by omega) a
      (by omega) (by omega) (ih (2*(m+1)) (by omega) (by omega))
    exact revMono t (by omega) (Nat.pow_le_pow_right (by decide) (by omega))

end Ternary

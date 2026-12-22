import Nonary.Cycle
import Nonary.Coeff
namespace Nonary

theorem closeCycle {H u j : Nat} (h : Fwd H (9^u)) (hu : 1 ≤ u) (hj : 2*u+1 ≤ j) :
    Cycle H (9^u) (9^j) := by
  intro c
  obtain ⟨f,hf⟩ := h c
  let N := 9^j
  refine ⟨fun i x => f i x ∧ x ≤ H+(N-i),?_,?_,?_,?_⟩
  · exact fun i _ _ x hx => ⟨(hf i (Nat.zero_le i)).1 x hx,by omega⟩
  · exact fun i hi _ x hx => (hf i hi).2.1 x hx.1
  · intro x hx
    have := hx.2
    unfold N at *
    omega
  intro i hi e x hx
  rw [Nat.zero_add] at e
  have l := hf i hi
  have d := l.2.1 x hx.1
  have t := l.2.2 x hx.1
  refine ⟨t,?_⟩
  have a := (hf (i+1) (by omega)).2.1 _ t
  by_cases late : N-1-i ≤ 9^u
  · have z := ds_le hu late
    have y := ds_le hu d
    have b := s_compl j i e
    have := hx.2
    unfold F N at *
    omega
  omega

theorem liftFwd (p a j H Q u : Nat) (ha : 9^p+8*a*9^j < 9^a)
    (hh : 8*a ≤ H) (hq : Q < 9^a) (hu : a+1 ≤ u)
    (h : Cycle H Q (9^j)) : Fwd (9^p) (9^u) := by
  intro c
  obtain ⟨f,hf⟩ := lateCycle h c
  let D := 9^a
  let N := 9^j
  have hbig : 9^(a+1) ≤ 9^u := Nat.pow_le_pow_right (by decide) hu
  rw [Nat.pow_succ] at hbig
  change 9^p+8*a*N < D at ha
  refine ⟨fun i x => if i < N then x ≤ 9^p+8*a*i else x<D ∨ f i (x-D),?_⟩
  intro i _
  dsimp only
  by_cases hi : i < N
  · have t := Nat.mul_le_mul_left (8*a) hi
    rw [Nat.mul_succ] at t
    simp only [if_pos hi]
    refine ⟨fun x hx => by omega,fun x hx => by unfold D at *; omega,?_⟩
    intro x hx
    have d := s_le_of_lt_pow a x (by change x < D; omega)
    unfold F
    split
    · rw [Nat.mul_succ]; omega
    exact Or.inl (by omega)
  have t := hf i (by omega)
  simp only [if_neg hi,if_neg (by omega : ¬i+1<N)]
  refine ⟨fun x hx => Or.inl (by omega),?_,?_⟩
  · intro x hx
    rcases hx with l|r
    · unfold D at *; omega
    have := t.2.1 _ r
    unfold D at *
    omega
  intro x hx
  by_cases sm : x<D
  · have := s_le_of_lt_pow a x sm
    apply Or.inr
    apply (hf (i+1) (by omega)).1
    unfold F
    omega
  have r := hx.resolve_left sm
  have z := t.2.1 _ r
  have b := t.2.2 _ r
  have e := s_prefix 1 a (x-D) (by omega)
  rw [Nat.one_mul,small 1 (by decide),show 9^a+(x-D)=x by unfold D at *; omega] at e
  apply Or.inr
  rw [show F x+0-(s i+c)-D=F (x-D)+1-(s i+c) by unfold F; omega]
  exact b

theorem smallFwd : Fwd (9^3) (9^8) :=
  liftFwd 3 7 4 192 843 8 (by decide) (by decide) (by decide) (by decide) cycle192

theorem lin40 (m : Nat) (hm : 4 ≤ m) : 100*m+150 ≤ 9^m := by
  induction hm with
  | refl => decide
  | step _ ih => rw [Nat.pow_succ]; omega

theorem forward (p : Nat) (hp : 3 ≤ p) : Fwd (9^p) (9^(3*p)) := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    by_cases first : p=3
    · subst p
      intro c
      obtain ⟨f,h⟩ := smallFwd c
      refine ⟨f,?_⟩
      intro i hi
      have b := h i hi
      exact ⟨b.1,fun x hx => Nat.le_trans (b.2.1 x hx) (by decide),b.2.2⟩
    by_cases tiny : p ≤ 10
    · have l : 9^p ≤ 9^10 := Nat.pow_le_pow_right (by decide) tiny
      exact liftFwd p 11 4 192 843 _ (by omega) (by decide) (by decide) (by omega) cycle192
    by_cases sm : p ≤ 12
    · have l : 9^p ≤ 9^12 := Nat.pow_le_pow_right (by decide) sm
      exact liftFwd p 13 4 192 843 _ (by omega) (by decide) (by decide) (by omega) cycle192
    obtain ⟨m,b,c⟩ := exponent (24*p) (by omega)
    have hm : 2 ≤ m := by
      by_cases h : m+1 ≤ 2
      · have t : 9^(m+1) ≤ 9^2 := Nat.pow_le_pow_right (by decide) h
        omega
      omega
    have hj : 2*(3*(m+1))+1 ≤ 2*p := by
      by_cases h : m < 4
      · omega
      have := lin40 m (by omega)
      omega
    have cyc := closeCycle (ih (m+1) (by omega) (by omega)) (by omega) hj
    refine liftFwd p (3*p-1) (2*p) _ _ _ ?_ (by omega) ?_ (by omega) cyc
    · have l := linear (p-1) (by omega)
      have b1 : 9^p ≤ 9^(2*p) := Nat.pow_le_pow_right (by decide) (by omega)
      have b2 := Nat.mul_lt_mul_of_pos_right (show 1+8*(3*p-1)<9^(p-1) by omega)
        (Nat.pow_pos (by decide : 0 < 9) (n := 2*p))
      rw [← Nat.pow_add,show p-1+2*p=3*p-1 by omega,Nat.add_mul,Nat.one_mul] at b2
      omega
    · have b1 : 9^(3*(m+1)+1) ≤ 9^(3*p-1) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.pow_succ] at b1
      have := grows (3*(m+1))
      omega

theorem latePower (p : Nat) (hp : 3 ≤ p) : Late (9^p) (9^(3*p)) (9^(6*p+1)) :=
  lateCycle (closeCycle (forward p hp) (by omega) (by omega)) 0

end Nonary

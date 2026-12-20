import Quaternary.Stride.Forward
import Quaternary.Forward
namespace Quaternary.Stride

theorem phaseShift {j i x a : Nat} (hj : 1≤j)
    (cost : s (i/L j)=1) (h : Slow i (4^a+x)) : Slow (i%L j) x := by
  have p := (splitRhoDiv i j hj)
  have := rhoMod i
  have := rhoMod (i%L j)
  have := digitMod (4^a)
  have := powSum a
  have even : i%2=(i%L j)%2 := by
    have t : 2∣L j := Nat.dvd_of_mod_eq_zero (evenL hj)
    exact (Nat.mod_mod_of_dvd _ t).symm
  unfold Slow at *
  omega

theorem liftFwd (p a j H Q : Nat) (hj : 1≤j) (ha : 4^p+(3*a+1)*L j < 4^a)
    (hh : 3*a+1 ≤ H) (hq : Q < 4^a) (hu : a+1 ≤ 3*p)
    (h : PowerCycle H Q (L j)) : Fwd (4^p) (4^(3*p)) := by
  intro e he c
  let allow := fun i x => c<e → Slow i (4^a+x)
  obtain ⟨f,hf⟩ := repeatCycle hj h.1 (e+1) c (L j) allow (by
    intro i hi l
    have t := s_pos (i/L j) ((Nat.le_div_iff_mul_le (lenPos hj)).mpr (by simpa using hi))
    exact ⟨by omega,h.2,fun x a' => phaseShift hj (by omega) (a' (by omega))⟩)
  let N := L j
  let D := 4^a
  have hbig : 4^(a+1) ≤ 4^(3*p) := Nat.pow_le_pow_right (by decide) hu
  rw [Nat.pow_succ] at hbig
  have pos : 0<N := lenPos hj
  change 4^p+(3*a+1)*N<D at ha
  refine ⟨0,fun i x => if i<N then x≤4^p+(3*a+1)*i else x<D ∨ f i (x-D),?_⟩
  intro i _
  dsimp only
  by_cases hi : i<N
  · have t := Nat.mul_le_mul_left (3*a+1) hi
    rw [Nat.mul_succ] at t
    refine ⟨?_,?_,?_,?_⟩
    · intro x hx;rw [if_pos hi];omega
    · intro x hx;rw [if_pos hi] at hx; unfold D at *;omega
    · intro x hx _
      rw [if_pos hi] at hx
      have d := s_le_of_lt_pow a x (by change _ < D;omega)
      unfold F
      split
      · rw [Nat.mul_succ];omega
      exact Or.inl (by omega)
    intro l x hx
    rw [Nat.mod_zero] at l
    rw [if_pos hi,l,Nat.mul_zero] at hx
    exact hx
  have t := hf i (by omega)
  refine ⟨?_,?_,?_,by simp;omega⟩
  · intro x hx
    rw [if_neg hi];exact .inl (by omega)
  · intro x hx
    rw [if_neg hi] at hx
    rcases hx with l|r
    · unfold D at *;omega
    have := t.2.1 _ r
    unfold D at *;omega
  intro x hx al
  rw [if_neg hi] at hx
  rw [if_neg (by omega : ¬i+1<N)]
  by_cases sm : x<D
  · have := s_le_of_lt_pow a x sm
    apply Or.inr
    apply (hf (i+1) (by omega)).1
    unfold F
    omega
  have r := hx.resolve_left sm
  have z := t.2.1 _ r
  have b := t.2.2.1 _ r (by
    unfold allow
    rw [show 4^a+(x-D)=x by unfold D at *;omega]
    exact al)
  have eq := s_prefix 1 a (x-D) (by omega)
  rw [Nat.one_mul,small 1 (by decide),show 4^a+(x-D)=x by unfold D at *;omega] at eq
  apply Or.inr
  rw [show F x+e-(rho i+c)-D=F (x-D)+(e+1)-(rho i+c) by unfold F;omega]
  exact b

theorem forward (p : Nat) (hp : 4 ≤ p) : Fwd (4^p) (4^(3*p)) := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    by_cases sm : p≤10
    · have t : 4^p ≤ 4^10 := Nat.pow_le_pow_right (by decide) sm
      exact liftFwd p 11 6 96 324 (by decide) (by change 4^p+34*2048<4194304;omega)
        (by decide) (by decide) (by omega) cycle96
    let q := 4+(p-11)/4
    let j := 6*q+3
    let a := 3*p-1
    have hq : 4≤q := by unfold q;omega
    have d := lin40 q hq
    have cyc := closeCycle (ih q (by unfold q;omega) hq) (by omega)
      (by unfold j;omega : 2*(3*q)+3≤j)
    have small : 4^(3*q)<4^a := by
      have g : 4^(3*q+1) ≤ 4^a := Nat.pow_le_pow_right (by decide) (by unfold a q;omega)
      rw [Nat.pow_succ] at g
      have := grows (3*q)
      omega
    refine liftFwd p a j _ _ (by unfold j;omega) ?_ (by unfold a q at *;omega)
      small (by unfold a;omega) cyc
    have le : 4^p ≤ 4^j := Nat.pow_le_pow_right (by decide) (by unfold j q;omega)
    have h := Nat.mul_lt_mul_of_pos_right (by unfold a q at *;omega : 1+(3*a+1)<4^q)
      (Nat.pow_pos (by decide : 0<4) (n:=j))
    rw [Nat.add_mul,Nat.one_mul,← Nat.pow_add] at h
    have e : 4^(q+j)≤4^a := Nat.pow_le_pow_right (by decide) (by unfold j a q;omega)
    have := twice (by omega : 1≤j)
    have := Nat.mul_le_mul_left (3*a+1) (by omega : L j≤4^j)
    omega

theorem latePower (p : Nat) (hp : 4≤p) : Late (4^p) (4^(3*p)) (L (6*p+3)) :=
  lateCycle (by omega) (closeCycle (forward p hp) (by omega) (by omega)).1
end Quaternary.Stride

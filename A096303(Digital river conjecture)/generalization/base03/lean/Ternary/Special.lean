import Ternary.Coeff
namespace Ternary

set_option exponentiation.threshold 2800 in
theorem tightRev (a : Nat) (ha : 3^18 ≤ a) :
    Rev (2*a+2) (3^(a/32)) := by
  obtain ⟨m,b,c⟩ := exponent (2*a+2) (by omega)
  have hm : 18 ≤ m := by
    by_cases h : m+1 ≤ 18
    · have r : 3^(m+1) ≤ 3^18 := Nat.pow_le_pow_right (by decide) h
      omega
    omega
  by_cases md : 2*(m+1) ≤ 512
  · have t := liftRev (m+1) (2*a+2) 1400 1395 (by omega)
      (by have r : 3^18 ≤ 3^(m+1) := Nat.pow_le_pow_right (by decide) (by omega); omega)
      (by omega) (by decide) (by decide) (revMono rev512 md (by decide))
    have e : 1400+1400 ≤ a/32 := by omega
    exact revMono t (by omega) (Nat.pow_le_pow_right (by decide) e)
  let u := 2*(m+1)/4
  have aux := linear u (by unfold u; omega)
  have e : m+1 ≤ 3^u := by unfold u at *; omega
  have d : 3^(u+5) ≤ 3^m := Nat.pow_le_pow_right (by decide) (by unfold u; omega)
  rw [Nat.pow_add] at d
  have t := liftRev (m+1) (2*a+2) (3^u) (3^u) (by omega) (by omega) e
      (by omega) (by omega) (bigRev (2*(m+1)) (by omega))
  exact revMono t (by omega) (Nat.pow_le_pow_right (by decide) (by omega))

theorem scaleShape (r : Nat) : scale r = 1094 ∨ 3^18 ≤ scale r := by
  cases r with
  | zero => exact Or.inl rfl
  | succ r =>
    have := scaleLower r
    exact Or.inr (Nat.pow_le_pow_right (by decide) (by omega : 18 ≤ scale r))

theorem smallExp (r : Nat) : ∃ u, 8 ≤ u ∧ 16*u+1 ≤ scale r ∧
    Rev (2*scale r+2) (3^u) := by
  have h := scaleLower r
  rcases scaleShape r with ha | ha
  · exact ⟨8,by decide,by omega, revMono rev2200 (by omega) (by decide)⟩
  exact ⟨scale r/32,by omega,by omega,tightRev _ ha⟩

theorem expBound (r : Nat) : ∃ U, 3*U ≤ 3^(scale r) ∧
    Comparison 3 (2*scale r+2) U := by
  obtain ⟨u,hu,he,h⟩ := smallExp r
  have h1 : Comparison 1 (2*scale r+2) (3^u) := h
  have h2 := boost (by decide : 1 ≤ 2) hu h1
  have h3 := boost (by decide : 2 ≤ 2) (by omega : 8 ≤ 4*u) h2
  have hp : 3^(4*(4*u)+1) ≤ 3^(scale r) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_succ] at hp
  exact ⟨_,by omega,h3⟩

/-- §5, the special bound along the actual tower of parameters. -/
theorem special (r : Nat) : Rev (2*scale r+2) (3*scale r) := by
  cases r with
  | zero => exact revMono rev2200 (by decide) (by decide)
  | succ r =>
    rw [scale]
    obtain ⟨U,hu,⟨f,hf⟩⟩ := expBound r
    let a := scale r
    let k := 3^a
    have hk : 0 < k := Nat.pow_pos (by decide)
    change 3*U ≤ k at hu
    refine ⟨fun i => 2*k+f i,fun i => ?_⟩
    have b := hf i
    have c := (hf (i+1)).2.1
    change 2*k+2 ≤ 2*k+f i ∧ 2*k+f i ≤ 3*k ∧ _
    refine ⟨by omega,by omega,?_⟩
    intro x hx
    dsimp only at hx ⊢
    by_cases h : x < 2*k
    · have d := s_le_of_lt_pow (a+1) x (by rw [Nat.pow_succ]; unfold k at *; omega)
      unfold F a at *
      omega
    have d := s_prefix 2 a (x-2*k) (by change x-2*k < k; omega)
    rw [show 2*3^a+(x-2*k)=x by change 2*k+(x-2*k)=x; omega,small 2 (by decide)] at d
    have e := b.2.2 (x-2*k) (by omega)
    unfold F at *
    omega

end Ternary

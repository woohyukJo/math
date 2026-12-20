import Quinary.Seeds
namespace Quinary

theorem powMono {a b : Nat} (h : a ≤ b) : 5^a ≤ 5^b := Nat.pow_le_pow_right (by decide) h

theorem mediumLift (m H d j : Nat) (hj : j=32000) (_hb : 5^7 ≤ H)
    (hc : H < 5^(m+1)) (md : 4*(m+1) ≤ 5^7) (hd : 64000 ≤ d)
    (large : 5^10 ≤ H) : Comparison 2 H (5^d) := by
  have t := liftRev (m+1) H j (5^7+31643) (by omega) (by omega)
      (by omega) (by omega) (by omega) (revMono revMedium (by decide) md (by decide))
  exact revMono t (by decide) (by omega) (powMono (by omega))

set_option exponentiation.threshold 3200 in
theorem bigRev (H : Nat) (hh : 5^7 ≤ H) : Comparison 2 H (5^(H/6)) := by
  induction H using Nat.strongRecOn with
  | ind H ih =>
    obtain ⟨m,b,c⟩ := exponent H (by omega)
    have hm : 7 ≤ m := by
      by_cases h : m+1 ≤ 7
      · have := powMono h
        omega
      omega
    have l := linear m (by omega)
    by_cases md : 4*(m+1) ≤ 3125
    · have t := liftRev (m+1) H 1600 6152 (by omega) (by omega) (by omega)
        (by decide) (by decide) (revMono rev2 (by decide) md (by decide))
      exact revMono t (by decide) (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
    by_cases mm : 4*(m+1) ≤ 5^7
    · have p : 5^10 ≤ 5^m := Nat.pow_le_pow_right (by decide) (by omega)
      exact mediumLift m H _ 32000 rfl hh c mm (by omega) (by omega)
    let u := 4*(m+1)/6
    have aux := linear u (by unfold u; omega)
    have a : m+1 ≤ 5^u := by unfold u at *; omega
    have d : 5^(u+2) ≤ 5^m := Nat.pow_le_pow_right (by decide) (by unfold u; omega)
    rw [Nat.pow_add] at d
    have t := liftRev (m+1) H (5^u) (5^u) (by omega) (by omega) a
      (by omega) (by omega) (ih (4*(m+1)) (by omega) (by omega))
    exact revMono t (by decide) (by omega) (Nat.pow_le_pow_right (by decide) (by omega))

theorem tight (a : Nat) (ha : 5^24 ≤ a) : Comparison 2 (4*a+8) (5^(a/8192)) := by
  obtain ⟨m,b,c⟩ := exponent (4*a+8) (by omega)
  have hm : 24 ≤ m := by
    by_cases h : m+1 ≤ 24
    · have t : 5^(m+1) ≤ 5^24 := Nat.pow_le_pow_right (by decide) h
      omega
    omega
  by_cases md : 4*(m+1) ≤ 5^7
  · exact mediumLift m _ _ 32000 rfl (by omega) c md (by omega) (by omega)
  let u := 4*(m+1)/6
  have aux := linear u (by unfold u; omega)
  have e : m+1 ≤ 5^u := by unfold u at *; omega
  have d : 5^(u+8) ≤ 5^m := Nat.pow_le_pow_right (by decide) (by unfold u; omega)
  rw [Nat.pow_add] at d
  have t := liftRev (m+1) (4*a+8) (5^u) (5^u) (by omega) (by omega) e
      (by omega) (by omega) (bigRev (4*(m+1)) (by omega))
  exact revMono t (by decide) (by omega) (Nat.pow_le_pow_right (by decide) (by omega))

theorem boostBig {b H u : Nat} (hb : b ≤ 7) (hu : 6 ≤ u)
    (h : Comparison b H (5^u)) : Comparison (b+1) H (5^(4*u)) := by
  apply boost hb (by omega) _ h
  have := linear u hu
  have d : 5^u ≤ 5^(4*u-(2*u+4)) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem shape (r : Nat) : scale r = 750 ∨ 5^24 ≤ scale r := by
  cases r with
  | zero => exact Or.inl rfl
  | succ r =>
    have := scaleLower r
    exact Or.inr (Nat.pow_le_pow_right (by decide) (by omega : 24 ≤ scale r))

set_option exponentiation.threshold 750 in
theorem expBound (r : Nat) : ∃ Q, 2*Q ≤ 5^(scale r) ∧
    Comparison 8 (4*scale r+8) Q := by
  rcases shape r with e | e
  · rw [e]
    have p : 5^(503+1) ≤ 5^750 := Nat.pow_le_pow_right (by decide) (by decide)
    rw [Nat.pow_succ] at p
    exact ⟨5^503,by omega, revMono rev8 (by decide) (by decide) (Nat.le_refl _)⟩
  have a := boostBig (by decide : 2 ≤ 7) (by omega) (tight _ e)
  have b := boostBig (by decide : 3 ≤ 7) (by omega) a
  have c := boostBig (by decide : 4 ≤ 7) (by omega) b
  have d := boostBig (by decide : 5 ≤ 7) (by omega) c
  have f := boostBig (by decide : 6 ≤ 7) (by omega) d
  have g := boostBig (by decide : 7 ≤ 7) (by omega) f
  refine ⟨_,?_,g⟩
  rw [Nat.mul_comm]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (by decide : 2 ≤ 5))
  rw [← Nat.pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Quinary

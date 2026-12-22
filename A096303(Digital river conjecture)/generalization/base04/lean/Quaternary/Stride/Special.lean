import Quaternary.Stride.Seeds
namespace Quaternary.Stride

theorem powMono {a b : Nat} (h : a ≤ b) : 4^a ≤ 4^b := Nat.pow_le_pow_right (by decide) h

theorem mediumLift (m H d j : Nat) (hj : j=(4^24)) (_hb : 4^24 ≤ H)
    (hc : H < 4^(m+1)) (md : 3*(m+1) ≤ 4^24) (hd : 2*(4^24) ≤ d)
    (large : 4^40 ≤ H) : Comparison 2 H (4^d) := by
  have t := liftRev (m+1) H j (4^24+4^22) (by omega) (by omega)
      (by omega) (by omega) (by omega) (revMono revMedium (by decide) md (by decide))
  exact revMono t (by decide) (by omega) (powMono (by omega))

set_option exponentiation.threshold 6200 in
theorem bigRev (H : Nat) (hh : 4^24 ≤ H) : Comparison 2 H (4^(H/6)) := by
  induction H using Nat.strongRecOn with
  | ind H ih =>
    obtain ⟨m,b,c⟩ := exponent H (by omega)
    have hm : 24 ≤ m := by
      by_cases h : m+1 ≤ 24
      · have := powMono h
        omega
      omega
    have l := linear m (by omega)
    by_cases md : 3*(m+1) ≤ 768
    · have t := liftRev (m+1) H 3100 6199 (by omega) (by omega) (by omega)
        (by decide) (by decide) (revMono rev2 (by decide) md (by decide))
      exact revMono t (by decide) (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
    by_cases mm : 3*(m+1) ≤ 4^24
    · have p : 4^40 ≤ 4^m := Nat.pow_le_pow_right (by decide) (by omega)
      exact mediumLift m H _ (4^24) rfl hh c mm (by omega) (by omega)
    let u := 3*(m+1)/6
    have aux := linear u (by unfold u; omega)
    have a : m+1 ≤ 4^u := by unfold u at *; omega
    have d : 4^(u+2) ≤ 4^m := Nat.pow_le_pow_right (by decide) (by unfold u; omega)
    rw [Nat.pow_add] at d
    have t := liftRev (m+1) H (4^u) (4^u) (by omega) (by omega) a
      (by omega) (by omega) (ih (3*(m+1)) (by omega) (by omega))
    exact revMono t (by decide) (by omega) (Nat.pow_le_pow_right (by decide) (by omega))

theorem tight (a : Nat) (ha : 4^40 ≤ a) : Comparison 2 (3*a+6) (4^(a/8192)) := by
  obtain ⟨m,b,c⟩ := exponent (3*a+6) (by omega)
  have hm : 24 ≤ m := by
    by_cases h : m+1 ≤ 24
    · have t : 4^(m+1) ≤ 4^24 := Nat.pow_le_pow_right (by decide) h
      omega
    omega
  by_cases md : 3*(m+1) ≤ 4^24
  · exact mediumLift m _ _ (4^24) rfl (by omega) c md (by omega) (by omega)
  let u := 3*(m+1)/6
  have aux := linear u (by unfold u; omega)
  have e : m+1 ≤ 4^u := by unfold u at *; omega
  have d : 4^(u+8) ≤ 4^m := Nat.pow_le_pow_right (by decide) (by unfold u; omega)
  rw [Nat.pow_add] at d
  have t := liftRev (m+1) (3*a+6) (4^u) (4^u) (by omega) (by omega) e
      (by omega) (by omega) (bigRev (3*(m+1)) (by omega))
  exact revMono t (by decide) (by omega) (Nat.pow_le_pow_right (by decide) (by omega))

theorem boostBig {b H u : Nat} (hb : b ≤ 5) (hu : 6 ≤ u)
    (h : Comparison b H (4^u)) : Comparison (b+1) H (4^(4*u)) := by
  apply boost hb (by omega) (by omega) _ h
  have := linear u hu
  have d : 4^u ≤ 4^(4*u-(2*u+4)) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem shape (r : Nat) : scale r = 250 ∨ 4^40 ≤ scale r := by
  cases r with
  | zero => exact Or.inl rfl
  | succ r =>
    have := scaleLower r
    exact Or.inr (Nat.pow_le_pow_right (by decide) (by omega : 40 ≤ scale r))

set_option exponentiation.threshold 250 in
theorem expBound (r : Nat) : ∃ Q, 2*Q ≤ 4^(scale r) ∧
    Comparison 6 (3*scale r+6) Q := by
  rcases shape r with e | e
  · rw [e]
    have p : 4^(233+1) ≤ 4^250 := Nat.pow_le_pow_right (by decide) (by decide)
    rw [Nat.pow_succ] at p
    exact ⟨4^233,by omega, revMono rev6 (by decide) (by decide) (Nat.le_refl _)⟩
  have a := boostBig (by decide : 2 ≤ 5) (by omega) (tight _ e)
  have b := boostBig (by decide : 3 ≤ 5) (by omega) a
  have c := boostBig (by decide : 4 ≤ 5) (by omega) b
  have d := boostBig (by decide : 5 ≤ 5) (by omega) c
  have g := d
  refine ⟨_,?_,g⟩
  rw [Nat.mul_comm]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (by decide : 2 ≤ 4))
  rw [← Nat.pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Quaternary.Stride

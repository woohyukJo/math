import Nonary.Seeds
namespace Nonary

theorem powMono {a b : Nat} (h : a ≤ b) : 9^a ≤ 9^b := Nat.pow_le_pow_right (by decide) h

theorem rev3 : Comparison 3 6561 (9^12) :=
  boost (u := 5) (by decide) (by decide) (by decide) (by decide)
    (revMono rev2 (by decide) (by decide) (by decide))

theorem revMedium : Comparison 2 (9^13) (9^13+9^12) := by
  obtain ⟨f,hf⟩ := rev3
  refine ⟨fun i => 9^13+f i,fun i => ?_⟩
  have a := hf i
  have b := hf (i+1)
  dsimp only
  refine ⟨by omega,by omega,?_⟩
  intro x hx
  by_cases h : x < 9^13
  · have := s_le_of_lt_pow 13 x h
    unfold F
    omega
  have c := s_prefix 1 13 (x-9^13) (by omega)
  rw [Nat.one_mul,show 9^13+(x-9^13)=x by omega,small 1 (by decide)] at c
  have t := a.2.2 (x-9^13) (by omega)
  unfold F at *
  omega

theorem mediumLift (m H d j : Nat) (hj : j=(9^13)) (_hb : 9^13 ≤ H)
    (hc : H < 9^(m+1)) (md : 8*(m+1) ≤ 9^13) (hd : 2*(9^13) ≤ d)
    (large : 9^30 ≤ H) : Comparison 2 H (9^d) := by
  have t := liftRev (m+1) H j (9^13+9^12) (by omega) (by omega)
      (by omega) (by omega) (by omega) (revMono revMedium (by decide) md (by decide))
  exact revMono t (by decide) (by omega) (powMono (by omega))

set_option exponentiation.threshold 3400 in
theorem bigRev (H : Nat) (hh : 9^13 ≤ H) : Comparison 2 H (9^(H/12)) := by
  induction H using Nat.strongRecOn with
  | ind H ih =>
    obtain ⟨m,b,c⟩ := exponent H (by omega)
    have hm : 13 ≤ m := by
      by_cases h : m+1 ≤ 13
      · have := powMono h
        omega
      omega
    have l := linear m (by omega)
    by_cases md : 8*(m+1) ≤ 6561
    · have t := liftRev (m+1) H 1700 13212 (by omega) (by omega) (by omega)
        (by decide) (by decide) (revMono rev2 (by decide) md (by decide))
      exact revMono t (by decide) (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
    by_cases mm : 8*(m+1) ≤ 9^13
    · have p : 9^30 ≤ 9^m := Nat.pow_le_pow_right (by decide) (by omega)
      exact mediumLift m H _ (9^13) rfl hh c mm (by omega) (by omega)
    let u := 8*(m+1)/12
    have aux := linear u (by unfold u; omega)
    have a : m+1 ≤ 9^u := by unfold u at *; omega
    have d : 9^(u+2) ≤ 9^m := Nat.pow_le_pow_right (by decide) (by unfold u; omega)
    rw [Nat.pow_add] at d
    have t := liftRev (m+1) H (9^u) (9^u) (by omega) (by omega) a
      (by omega) (by omega) (ih (8*(m+1)) (by omega) (by omega))
    exact revMono t (by decide) (by omega) (Nat.pow_le_pow_right (by decide) (by omega))

theorem tight (a : Nat) (ha : 9^40 ≤ a) : Comparison 2 (8*a+16) (9^(a/(4^15))) := by
  obtain ⟨m,b,c⟩ := exponent (8*a+16) (by omega)
  have hm : 40 ≤ m := by
    by_cases h : m+1 ≤ 40
    · have t : 9^(m+1) ≤ 9^40 := Nat.pow_le_pow_right (by decide) h
      omega
    omega
  by_cases md : 8*(m+1) ≤ 9^13
  · exact mediumLift m _ _ (9^13) rfl (by omega) c md (by omega) (by omega)
  let u := 8*(m+1)/12
  have aux := linear u (by unfold u; omega)
  have e : m+1 ≤ 9^u := by unfold u at *; omega
  have d : 9^(u+12) ≤ 9^m := Nat.pow_le_pow_right (by decide) (by unfold u; omega)
  rw [Nat.pow_add] at d
  have t := liftRev (m+1) (8*a+16) (9^u) (9^u) (by omega) (by omega) e
      (by omega) (by omega) (bigRev (8*(m+1)) (by omega))
  exact revMono t (by decide) (by omega) (Nat.pow_le_pow_right (by decide) (by omega))

theorem boostBig {b H u : Nat} (hb : b ≤ 15) (hu : 6 ≤ u)
    (h : Comparison b H (9^u)) : Comparison (b+1) H (9^(4*u)) := by
  apply boostFlexible (J := 2*u+4) (by omega) hb (by omega) (by omega) _ h
  have := linear u hu
  have d : 9^u ≤ 9^(4*u-(2*u+4)) := powMono (by omega)
  omega
end Nonary

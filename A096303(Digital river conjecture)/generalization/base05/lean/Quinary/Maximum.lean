import Quinary.Kernel
namespace Quinary
open Base

def lowMax (r : Nat) := (5714383003480678198630837341126066468276662056757398462795872754149674502062709350843094193663638255822491129025997858733181577596717070721902164166123313375431855247716459869345812535022726378661741536118046228928940481790568830323684990133805036938060932269731433028568938832760808707249547921064448 >>> (8*r))%256
set_option maxRecDepth 2048 in
theorem lowMaxCheck :
    allN (fun x => decide (x+ds x ≤ lowMax x) && decide (x ≤ lowMax x) &&
      decide (lowMax (x-1) ≤ lowMax x)) 125 = true := by decide +kernel

theorem lowMaxSpec {x y : Nat} (h : x ≤ y) (hy : y < 125) : F x ≤ lowMax y := by
  induction h with
  | refl =>
    have := allN_spec lowMaxCheck _ hy
    simp only [ds_eq,Bool.and_eq_true,decide_eq_true_eq] at this
    exact this.1.1
  | @step y h ih =>
    have t := allN_spec lowMaxCheck _ hy
    simp only [ds_eq,Bool.and_eq_true,decide_eq_true_eq,Nat.add_sub_cancel] at t
    exact Nat.le_trans (ih (by omega)) t.2

/-- A three-digit lookup table and a separate check at the previous boundary. -/
def high (x : Nat) : Nat :=
  let a := x/125
  let r := x%125
  max (125*a+ds a+lowMax r) (125*a-1+12+ds (a-1))

theorem split125 (x : Nat) : s x = s (x/125)+s (x%125) := by
  have h := s_prefix (x/125) 3 (x%125) (by change x%125<125; omega)
  rw [show 5^3 = 125 by decide, show x/125*125+x%125=x by omega] at h
  exact h

theorem highSpec {x y : Nat} (hx : x ≤ y) (hy : y < 390625) : F x ≤ high y := by
  unfold high
  simp only [ds_eq]
  by_cases h : x/125=y/125
  · have t := lowMaxSpec (x := x%125) (y := y%125) (by omega) (by omega)
    unfold F at *
    rw [split125 x,h]
    omega
  by_cases l : x/125=y/125-1
  · have a := s_le_of_lt_pow 3 (x%125) (by change _ < 125; omega)
    unfold F
    rw [split125 x,l]
    omega
  have a := s_le_of_lt_pow 8 x (by change _ < 390625; omega)
  unfold F
  omega

end Quinary

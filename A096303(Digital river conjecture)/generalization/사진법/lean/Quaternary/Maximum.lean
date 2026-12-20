import Quaternary.Kernel
namespace Quaternary
open Base

def lowMax (r : Nat) := (3785321617581945939670708181502496684160067015007881830644554881198148784032140205865273403751527224591568481346759135875179480809992727041972797480108544 >>> (8*r))%256
set_option maxRecDepth 2048 in
theorem lowMaxCheck :
    allN (fun x => decide (x+ds x ≤ lowMax x) && decide (x ≤ lowMax x) &&
      decide (lowMax (x-1) ≤ lowMax x)) 64 = true := by decide +kernel

theorem lowMaxSpec {x y : Nat} (h : x ≤ y) (hy : y < 64) : F x ≤ lowMax y := by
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
  let a := x/64
  let r := x%64
  max (64*a+ds a+lowMax r) (64*a-1+9+ds (a-1))

theorem split64 (x : Nat) : s x = s (x/64)+s (x%64) := by
  have h := s_prefix (x/64) 3 (x%64) (by change x%64<64; omega)
  rw [show 4^3 = 64 by decide, show x/64*64+x%64=x by omega] at h
  exact h

theorem highSpec {x y : Nat} (hx : x ≤ y) (hy : y < 65536) : F x ≤ high y := by
  unfold high
  simp only [ds_eq]
  by_cases h : x/64=y/64
  · have t := lowMaxSpec (x := x%64) (y := y%64) (by omega) (by omega)
    unfold F at *
    rw [split64 x,h]
    omega
  by_cases l : x/64=y/64-1
  · have a := s_le_of_lt_pow 3 (x%64) (by change _ < 64; omega)
    unfold F
    rw [split64 x,l]
    omega
  have a := s_le_of_lt_pow 8 x (by change _ < 65536; omega)
  unfold F
  omega

end Quaternary

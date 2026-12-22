import Nonary.Kernel
namespace Nonary
open Base

def lowMax (r : Nat) := (439675999818038636407504990463306650697150019265346903698119752049240515714898422825017581917019208892369995739363155014744447109097380805981880613749041375291865371795687258816811999420941074944 >>> (8*r))%256
set_option maxRecDepth 2048 in
theorem lowMaxCheck :
    allN (fun x => decide (x+ds x ≤ lowMax x) && decide (x ≤ lowMax x) &&
      decide (lowMax (x-1) ≤ lowMax x)) 81 = true := by decide +kernel

theorem lowMaxSpec {x y : Nat} (h : x ≤ y) (hy : y < 81) : F x ≤ lowMax y := by
  induction h with
  | refl =>
    have := allN_spec lowMaxCheck _ hy
    simp only [ds_eq,Bool.and_eq_true,decide_eq_true_eq] at this
    exact this.1.1
  | @step y h ih =>
    have t := allN_spec lowMaxCheck _ hy
    simp only [ds_eq,Bool.and_eq_true,decide_eq_true_eq,Nat.add_sub_cancel] at t
    exact Nat.le_trans (ih (by omega)) t.2

/-- A two-digit lookup table and a separate check at the previous boundary. -/
def high (x : Nat) : Nat :=
  let a := x/81
  let r := x%81
  max (81*a+ds a+lowMax r) (81*a-1+16+ds (a-1))

theorem split81 (x : Nat) : s x = s (x/81)+s (x%81) := by
  have h := s_prefix (x/81) 2 (x%81) (by change x%81<81; omega)
  rw [show 9^2 = 81 by decide, show x/81*81+x%81=x by omega] at h
  exact h

theorem highSpec {x y : Nat} (hx : x ≤ y) (hy : y < 43046721) : F x ≤ high y := by
  unfold high
  simp only [ds_eq]
  by_cases h : x/81=y/81
  · have t := lowMaxSpec (x := x%81) (y := y%81) (by omega) (by omega)
    unfold F at *
    rw [split81 x,h]
    omega
  by_cases l : x/81=y/81-1
  · have a := s_le_of_lt_pow 2 (x%81) (by change _ < 81; omega)
    unfold F
    rw [split81 x,l]
    omega
  have a := s_le_of_lt_pow 8 x (by change _ < 43046721; omega)
  unfold F
  omega

end Nonary

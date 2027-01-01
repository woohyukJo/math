import Classification.General.PreInnerStrict

/-! Once a recovery is open, its endpoint precedes the last digit block of any simple deadline. Thus the usual barrier holds throughout the part used for counting. -/
namespace Classification.General.PreFast.Strict
open PreInner Barrier Reverse
variable {b B i q n t h j r s T : Nat} {x : Nat → Int} {A p L y z : Int}

theorem protected_end (hb : 11 ≤ b) (hB : margin b ≤ B)
    (hq : 1≤q) (top : q<b)
    (start : i ≤ t) (finish : t ≤ q*b^(n-1)) (pos : 0 ≤ x i) (safe : Safe b B x i)
    (small : ∀ j, i ≤ j → j ≤ t → x j < ↑((q*b^n) : Nat))
    (steps : Lower b B ((q*b^n)) (q*b^(n-1)) x i) :
    q*b^(n-1)+3 < t+b → Safe b B x t := by
  intro near
  generalize rem : t-i = l
  induction l using Nat.strongRecOn generalizing i with
  | ind l ih =>
    by_cases final : i = t
    · subst i
      exact safe
    have early : i < q*b^(n-1) := by omega
    have now := small i (Nat.le_refl _) start
    have step := steps i (Nat.le_refl _) (by omega) pos now
    have cast : (↑(x i).toNat : Int)+digits b (x i).toNat+B-digits b i ≤ x (i+1) := by omega
    by_cases next : Safe b B x (i+1)
    · have good : 0 ≤ x (i+1) := by
        by_cases big : 4 ≤ i+1
        · have le := Nat.mul_le_mul_left b big
          rw [Nat.mul_comm b 4] at le
          unfold Safe at next
          omega
        have pay : 9 ≤ B := by unfold margin at hB; omega
        rw [digits_small (by omega : 2 ≤ b) i (by omega)] at step
        omega
      exact ih (t-(i+1)) (by omega) (by omega : i+1 ≤ t) good next
        (fun j h e => small j (by omega) e) (steps.later (by omega)) rfl
    have above : b*i ≤ (x i).toNat := by
      apply Nat.le_of_not_gt
      intro below
      exact next (preserve_below hb hB below (by unfold Safe at safe; omega) cast)
    obtain ⟨k,T,carry,left,_,fit,prior,_,gap⟩ :=
      carry_of_loss hb hB above cast (Int.lt_of_not_ge next)
    have under : (x i).toNat < q*b^n := by omega
    have room := carry.deadline_gap hq top prior under
    obtain ⟨order,before,_⟩ := carry.target hq top prior under
    have co := carry.order
    have factor := Nat.pow_le_pow_right (by omega : 0<b) (by omega : 1≤k-1)
    rw [Nat.pow_one] at factor
    have ample := pow_grows (by omega : 2 ≤ b) (k-1)
    have R := carry.repair hB steps (by omega) left fit before gap
    obtain ⟨j,low,high,restored,mid⟩ := R.recover
    have done : j≤t := by omega
    have ready : Safe b B x j := by
      have pay : 9 ≤ B := by unfold margin at hB; omega
      have le := Nat.mul_le_mul_left b high
      rw [Nat.mul_add,Nat.mul_comm b 3] at le
      unfold deficit at restored
      unfold Safe
      omega
    have good : 0 ≤ x j := by unfold deficit at restored;omega
    exact ih (t-j) (by omega) done good ready
      (fun r h e => small r (by omega) e) (steps.later (by omega)) rfl

end Classification.General.PreFast.Strict

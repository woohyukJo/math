import ZeroCycle.Short.Gap0
import ZeroCycle.Short.Gap1
import ZeroCycle.Short.Gap2
import ZeroCycle.Short.Gap3
import ZeroCycle.Short.GapBound
namespace ZeroCycle.Short.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

theorem gapChecked : gapOK D=true := by
  have := R.low
  have := R.maxD
  rcases (show D=5 ∨ D=6 ∨ D=7 ∨ D=8 ∨ D=9 ∨ D=10 ∨ D=11 ∨ D=12 ∨ D=13 ∨ D=14 ∨ D=15 by omega) with
    h|h|h|h|h|h|h|h|h|h|h
  · rw [h];exact gap5
  · rw [h];exact gap6
  · rw [h];exact gap7
  · rw [h];exact gap8
  · rw [h];exact gap9
  · rw [h];exact gap10
  · rw [h];exact gap11
  · rw [h];exact gap12
  · rw [h];exact gap13
  · rw [h];exact gap14
  · rw [h];exact gap15

theorem terminalGap {y : Nat → Int} (r : R.Rising y) : (R.Δ:Int)≤y 0 := by
  have a := of_decide_eq_true R.gapChecked
  have aux (j n : Nat) (hi : j≤R.span) (hn : (n:Int)≤y j+bias D) :
      (descend D 0 j n:Int)≤y 0+bias D := by
    induction j generalizing n with
    | zero => exact hn
    | succ j ih =>
      rw [descend,Nat.zero_add]
      exact ih _ (by omega) (R.nextGap_ok r hi hn)
  have g := aux R.span 0 (by omega) (by
    have := r.low _ (Nat.le_refl _)
    rw [bias,R.B_eq]
    omega)
  have e : gapLen D=R.span := by unfold gapLen span;rw [R.B_eq]
  have w : gapTarget D=R.Δ := by
    unfold gapTarget Δ p₀ M
    rw [← R.base]
    split <;> rfl
  rw [e,w] at a
  omega

end ZeroCycle.Short.Radix

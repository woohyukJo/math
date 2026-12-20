/-
  A096303 proof candidate, Section 3: the finite checks `early`, the inverse table
  and `cap` of `verify.py`, run by `native_decide` (adds the axiom `Lean.ofReduceBool`).
-/
import DRCarry
import DRTables

namespace DR
namespace Cand

/-- **`early`.** Every `0 ≤ v < i ≤ 6` exits by time 109 as described. -/
theorem early_all : ∀ i (x : Nat), 1 ≤ i → i ≤ 6 → x < i → EarlyExit i x :=
  earlyOk_sound (by native_decide)

/-- **Inverse table.** Predecessors in `[0, 128)` of 60 at clock 64:
    `{64}, {66}, {67, 68}, {67, 68}, {69}, {69}, {69}, ∅` at clocks 63, …, 56. -/
theorem inv_table : ∀ t (x : Nat), 56 ≤ t → t < 64 → x < 128 →
    (diagStep t x ∈ predSet (t + 1) ↔ (x : Int) ∈ predSet t) :=
  invOk_sound (by native_decide)

/-- **`short`.** Small carries `k < 32`: after a loss the local run reaches a checkpoint by
    `C + 5` inside the two blocks with lag `≤ 36`, except `k = 6`, `(64, 60)` from `u = 1, z = 0`. -/
theorem short_all : ∀ k u z, 1 ≤ k → k ≤ 31 → 1 ≤ u → u ≤ k → u ≤ 2 ^ k → z ≤ k → z < 2 ^ k →
    ((2 ^ k - u + 1 : Nat) : Int) ≤ diagStep (2 ^ k - u) ((2 ^ k + z : Nat) : Int) ∨
    (3 ≤ k ∧ ShortPass k (2 ^ k) (k = 6 ∧ u = 1 ∧ z = 0) (2 ^ k - u + 1)
      (diagStep (2 ^ k - u) ((2 ^ k + z : Nat) : Int))) :=
  shortOk_sound (by native_decide)

/-- **`cap`.** The capped leaf bound at `k = 16, 17`. -/
theorem cap_16 : CapLeaf 16 := capOk_sound 16 (by decide) (by native_decide)
theorem cap_17 : CapLeaf 17 := capOk_sound 17 (by decide) (by native_decide)

end Cand
end DR

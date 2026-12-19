/-
  A096303 proof candidate, Section 3: the finite checks `carry`, `early`, the inverse table
  and `cap` of `verify.py`, run by `native_decide` (adds the axiom `Lean.ofReduceBool`).
-/
import DRDiag

namespace DR
namespace Cand

/-- **`carry`.** Eq. `gap` for every `32 ≤ k < 4096`. -/
theorem carry_all : ∀ k, 32 ≤ k → k < 4096 → CarryGap k :=
  carryAll_sound 32 4064 (by decide) (by native_decide)

/-- **`early`.** Every `0 ≤ v < i ≤ 6` exits by time 109 as described. -/
theorem early_all : ∀ i (x : Nat), 1 ≤ i → i ≤ 6 → x < i → EarlyExit i x :=
  earlyOk_sound (by native_decide)

/-- **Inverse table.** Predecessors in `[0, 128)` of 60 at clock 64:
    `{64}, {66}, {67, 68}, {67, 68}, {69}, {69}, {69}, ∅` at clocks 63, …, 56. -/
theorem inv_table : ∀ t (x : Nat), 56 ≤ t → t < 64 → x < 128 →
    (diagStep t x ∈ predSet (t + 1) ↔ (x : Int) ∈ predSet t) :=
  invOk_sound (by native_decide)

/-- **`cap`.** The capped leaf bound at `k = 16, 17`. -/
theorem cap_16 : CapLeaf 16 := capOk_sound 16 (by decide) (by native_decide)
theorem cap_17 : CapLeaf 17 := capOk_sound 17 (by decide) (by native_decide)

end Cand
end DR

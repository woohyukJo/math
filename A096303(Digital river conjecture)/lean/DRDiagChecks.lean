/-
  A096303 proof candidate, Section 3: the finite checks `early`, the inverse table
  and `cap` of `verify.py`, run by `native_decide` (adds the axiom `Lean.ofReduceBool`).
-/
import DRShort
import DRTables

namespace DR
namespace Cand

/-- **`early`.** Every `0 ≤ v < i ≤ 6` exits by time 109 as described. -/
theorem early_all : ∀ i (x : Nat), 1 ≤ i → i ≤ 6 → x < i → EarlyExit i x :=
  earlyOk_sound (by native_decide)

/-- **`cap`.** The capped leaf bound at `k = 16, 17`. -/
theorem cap_16 : CapLeaf 16 := capOk_sound 16 (by decide) (by native_decide)
theorem cap_17 : CapLeaf 17 := capOk_sound 17 (by decide) (by native_decide)

end Cand
end DR

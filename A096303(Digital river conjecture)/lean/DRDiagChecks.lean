/-
  A096303 proof candidate, Section 3: the finite check `early` of `verify.py`, run by
  `native_decide` (adds the axiom `Lean.ofReduceBool`).
-/
import DRShort

namespace DR
namespace Cand

/-- **`early`.** Every `0 ≤ v < i ≤ 6` exits by time 109 as described. -/
theorem early_all : ∀ i (x : Nat), 1 ≤ i → i ≤ 6 → x < i → EarlyExit i x :=
  earlyOk_sound (by native_decide)

end Cand
end DR

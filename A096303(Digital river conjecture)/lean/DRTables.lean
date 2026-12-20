/-
  A096303 proof candidate, Lemma 2 (table): the two fixed-point checks of `reverse` in
  `verify.py` still used by the base `K = 1024`, run by `native_decide` (adds `Lean.ofReduceBool`).
  `m = bits(N) + b` and the first fixed depth `d0` are those of `verify.py` and the paper.
-/
import DRCompare

namespace DR
namespace Cand

theorem rev_1025_1 : RevBound 1 1025 1844 :=
  checkRev_sound 1 1025 1844 12 13 (by decide) (by decide) (by native_decide)

theorem rev_2050_1 : RevBound 1 2050 8192 :=
  checkRev_sound 1 2050 8192 15 16 (by decide) (by decide) (by native_decide)

end Cand
end DR

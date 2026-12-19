/-
  A096303 proof candidate, Lemma 2 (table): the five fixed-point checks of `reverse` in
  `verify.py`, run by `native_decide` (adds the axiom `Lean.ofReduceBool`).
  `m = bits(N) + b` and the first fixed depth `d0` are those of `verify.py` and the paper.
-/
import DRCompare

namespace DR
namespace Cand

theorem rev_128_1 : RevBound 1 128 512 :=
  checkRev_sound 1 128 512 11 12 (by decide) (by decide) (by native_decide)

theorem rev_128_2 : RevBound 2 128 4096 :=
  checkRev_sound 2 128 4096 15 16 (by decide) (by decide) (by native_decide)

theorem rev_1025_1 : RevBound 1 1025 1844 :=
  checkRev_sound 1 1025 1844 12 13 (by decide) (by decide) (by native_decide)

theorem rev_2050_1 : RevBound 1 2050 8192 :=
  checkRev_sound 1 2050 8192 15 16 (by decide) (by decide) (by native_decide)

theorem rev_1028_2 : RevBound 2 1028 65536 :=
  checkRev_sound 2 1028 65536 19 20 (by decide) (by decide) (by native_decide)

/-- **Lemma 2 (table).** -/
theorem revlem_table :
    RevBound 1 128 512 ∧ RevBound 2 128 4096 ∧ RevBound 1 1025 1844 ∧
    RevBound 1 2050 8192 ∧ RevBound 2 1028 65536 :=
  ⟨rev_128_1, rev_128_2, rev_1025_1, rev_2050_1, rev_1028_2⟩

end Cand
end DR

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

/-! ## Lemma 3, small floors: the `forward` checks (`H = 2^p`, return at time `2^j`) -/

theorem fwd_2 : FwdRet 0 (2 ^ 2) ((2 ^ 2) ^ 3) 5 :=
  fwdOk_ret _ _ 5 (by decide) (by native_decide)

theorem fwd_3 : FwdRet 0 (2 ^ 3) ((2 ^ 3) ^ 3) 6 :=
  fwdOk_ret _ _ 6 (by decide) (by native_decide)

theorem fwd_4 : FwdRet 0 (2 ^ 4) ((2 ^ 4) ^ 3) 7 :=
  fwdOk_ret _ _ 7 (by decide) (by native_decide)

theorem fwd_5 : FwdRet 0 (2 ^ 5) ((2 ^ 5) ^ 3) 9 :=
  fwdOk_ret _ _ 9 (by decide) (by native_decide)

theorem fwd_6 : FwdRet 0 (2 ^ 6) ((2 ^ 6) ^ 3) 10 :=
  fwdOk_ret _ _ 10 (by decide) (by native_decide)

theorem fwd_7 : FwdRet 0 (2 ^ 7) ((2 ^ 7) ^ 3) 11 :=
  fwdOk_ret _ _ 11 (by decide) (by native_decide)

theorem fwd_8 : FwdRet 0 (2 ^ 8) ((2 ^ 8) ^ 3) 12 :=
  fwdOk_ret _ _ 12 (by decide) (by native_decide)

theorem fwd_9 : FwdRet 0 (2 ^ 9) ((2 ^ 9) ^ 3) 14 :=
  fwdOk_ret _ _ 14 (by decide) (by native_decide)

theorem fwd_10 : FwdRet 0 (2 ^ 10) ((2 ^ 10) ^ 3) 15 :=
  fwdOk_ret _ _ 15 (by decide) (by native_decide)

theorem fwd_11 : FwdRet 0 (2 ^ 11) ((2 ^ 11) ^ 3) 16 :=
  fwdOk_ret _ _ 16 (by decide) (by native_decide)

theorem fwd_12 : FwdRet 0 (2 ^ 12) ((2 ^ 12) ^ 3) 17 :=
  fwdOk_ret _ _ 17 (by decide) (by native_decide)

theorem fwd_13 : FwdRet 0 (2 ^ 13) ((2 ^ 13) ^ 3) 18 :=
  fwdOk_ret _ _ 18 (by decide) (by native_decide)

theorem fwd_14 : FwdRet 0 (2 ^ 14) ((2 ^ 14) ^ 3) 19 :=
  fwdOk_ret _ _ 19 (by decide) (by native_decide)

theorem fwd_15 : FwdRet 0 (2 ^ 15) ((2 ^ 15) ^ 3) 21 :=
  fwdOk_ret _ _ 21 (by decide) (by native_decide)

/-- **Lemma 3 for `2 ≤ p ≤ 15`.** -/
theorem asc_small (p : Nat) (h2 : 2 ≤ p) (h15 : p ≤ 15) :
    ∀ i, ascRun (2 ^ p) i ≤ (2 ^ p) ^ 3 := by
  match p, h2, h15 with
  | 2, _, _ => exact fwd_2.all
  | 3, _, _ => exact fwd_3.all
  | 4, _, _ => exact fwd_4.all
  | 5, _, _ => exact fwd_5.all
  | 6, _, _ => exact fwd_6.all
  | 7, _, _ => exact fwd_7.all
  | 8, _, _ => exact fwd_8.all
  | 9, _, _ => exact fwd_9.all
  | 10, _, _ => exact fwd_10.all
  | 11, _, _ => exact fwd_11.all
  | 12, _, _ => exact fwd_12.all
  | 13, _, _ => exact fwd_13.all
  | 14, _, _ => exact fwd_14.all
  | 15, _, _ => exact fwd_15.all
  | 0, h, _ => omega
  | 1, h, _ => omega
  | _ + 16, _, h => omega

end Cand
end DR

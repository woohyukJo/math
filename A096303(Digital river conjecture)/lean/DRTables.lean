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

/-- **Lemma 2 (moderate floors).** `H ≤ 2^63` ⇒ `R₁(H) ≤ max(8192, 2H) + 4096`:
    pivot at the least power of two `P ≥ max(8192, H)`, excess dominated by `R₂(128) ≤ 4096`. -/
theorem revlem_mid (H : Nat) (h2 : 2 ≤ H) (hH : H ≤ 2 ^ 63) :
    RevBound 1 H (max 8192 (2 * H) + 4096) := by
  obtain ⟨a, ha1, hXa, haX⟩ := pow2_above (max 8192 H) (by omega)
  have hpa : 2 ^ a = 2 * 2 ^ (a - 1) := by
    have e : a = (a - 1) + 1 := by omega
    conv => lhs; rw [e]
    rw [Nat.pow_succ]; omega
  -- 13 ≤ a ≤ 64
  have h13 : 13 ≤ a := by
    rcases Nat.lt_or_ge a 13 with h | h
    · have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show a ≤ 12 by omega)
      have : (2 : Nat) ^ 12 = 4096 := by decide
      omega
    · exact h
  have h64 : a ≤ 64 := by
    rcases Nat.lt_or_ge 64 a with h | h
    · have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 63 ≤ a - 1 by omega)
      omega
    · exact h
  have h4096 : 4096 < 2 ^ a := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) h13
    have : (2 : Nat) ^ 13 = 8192 := by decide
    omega
  have h := rev_dominate a H 128 4096 1 2 (by omega) (by omega) (by decide) rev_128_2 h4096
  apply h.mono
  -- 2^a ≤ max(8192, 2H)
  rcases Nat.lt_or_ge 8192 H with hH8 | hH8
  · omega
  · have : a ≤ 13 := by
      rcases Nat.lt_or_ge 13 a with h' | h'
      · have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 13 ≤ a - 1 by omega)
        have : (2 : Nat) ^ 13 = 8192 := by decide
        omega
      · exact h'
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) this
    have : (2 : Nat) ^ 13 = 8192 := by decide
    omega

theorem seven_le_pow (q : Nat) (hq : 6 ≤ q) : 7 * q + 11 ≤ 2 ^ q := by
  obtain ⟨j, rfl⟩ : ∃ j, q = 6 + j := ⟨q - 6, by omega⟩
  clear hq
  induction j with
  | zero => decide
  | succ j ih => rw [← Nat.add_assoc, Nat.pow_succ]; omega

/-- Parameters of Lemma 3 at `p ≥ 16`: `p' = ⌈log₂(3p)⌉` (up to the exact power). -/
theorem asc_params (p : Nat) (hp : 16 ≤ p) :
    ∃ p', 2 ≤ p' ∧ p' + 1 ≤ p ∧ 3 * p < 2 ^ p' ∧ 7 * p' + 4 ≤ 3 * p := by
  have h1 := @Nat.lt_log2_self (3 * p)
  have h2 := Nat.log2_self_le (show 3 * p ≠ 0 by omega)
  generalize Nat.log2 (3 * p) = q at h1 h2
  have hq5 : 5 ≤ q := by
    rcases Nat.lt_or_ge q 5 with h | h
    · have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show q + 1 ≤ 5 by omega)
      have : (2 : Nat) ^ 5 = 32 := by decide
      omega
    · exact h
  have hqp : q + 2 < p := by
    rcases Nat.lt_or_ge q (p - 2) with h | h
    · omega
    · have := Nat.pow_le_pow_right (show 0 < 2 by decide) h
      have := lin_le_pow (p - 2) (by omega)
      omega
  refine ⟨q + 1, by omega, by omega, h1, ?_⟩
  rcases Nat.lt_or_ge q 6 with h | h
  · omega
  · have := seven_le_pow q h; omega

end Cand
end DR

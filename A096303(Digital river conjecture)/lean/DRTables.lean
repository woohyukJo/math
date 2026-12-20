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

end Cand
end DR

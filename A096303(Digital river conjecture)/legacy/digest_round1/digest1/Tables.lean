/-
  Digest 1 — Finite tables for Lemmas 2 & 3 (`native_decide`), plus `revlem_mid` & `asc_params`.
-/
import Compare

namespace DR
namespace Cand

/-! ## Lemma 2 (table) -/

theorem rev_128_1  : RevBound 1 128 512   := checkRev_sound 1 128 512 11 12 (by decide) (by decide) (by native_decide)
theorem rev_128_2  : RevBound 2 128 4096  := checkRev_sound 2 128 4096 15 16 (by decide) (by decide) (by native_decide)
theorem rev_1025_1 : RevBound 1 1025 1844 := checkRev_sound 1 1025 1844 12 13 (by decide) (by decide) (by native_decide)
theorem rev_2050_1 : RevBound 1 2050 8192 := checkRev_sound 1 2050 8192 15 16 (by decide) (by decide) (by native_decide)
theorem rev_1028_2 : RevBound 2 1028 65536 := checkRev_sound 2 1028 65536 19 20 (by decide) (by decide) (by native_decide)

theorem revlem_table :
    RevBound 1 128 512 ∧ RevBound 2 128 4096 ∧ RevBound 1 1025 1844 ∧
    RevBound 1 2050 8192 ∧ RevBound 2 1028 65536 :=
  ⟨rev_128_1, rev_128_2, rev_1025_1, rev_2050_1, rev_1028_2⟩

/-- **Lemma 2 (moderate floors).** `H ≤ 2^63` ⇒ `R₁(H) ≤ max(8192, 2H) + 4096`. -/
theorem revlem_mid (H : Nat) (h2 : 2 ≤ H) (hH : H ≤ 2 ^ 63) :
    RevBound 1 H (max 8192 (2 * H) + 4096) := by
  obtain ⟨a, ha1, hXa, haX⟩ := pow2_above (max 8192 H) (by omega)
  have := pow2_pred ha1
  have h13 : 13 ≤ a := by
    rcases Nat.lt_or_ge a 13 with h | h
    · have := pow2_mono (show a ≤ 12 by omega)
      have : (2 : Nat) ^ 12 = 4096 := by decide
      omega
    · exact h
  have h63 : a ≤ 63 := by
    rcases Nat.lt_or_ge 63 a with h | h
    · have := pow2_mono (show 63 ≤ a - 1 by omega); omega
    · exact h
  have h4096 : 4096 < 2 ^ a := by
    have := pow2_mono h13
    have : (2 : Nat) ^ 13 = 8192 := by decide
    omega
  refine (rev_dominate a H 128 4096 1 2 (by omega) (by omega) (by decide) rev_128_2 h4096).mono ?_
  rcases Nat.lt_or_ge 8192 H with _ | _
  · omega
  · have ha13 : a ≤ 13 := by
      rcases Nat.lt_or_ge 13 a with h' | h'
      · have := pow2_mono (show 13 ≤ a - 1 by omega)
        have : (2 : Nat) ^ 13 = 8192 := by decide
        omega
      · exact h'
    have := pow2_mono ha13
    have : (2 : Nat) ^ 13 = 8192 := by decide
    omega

/-! ## Lemma 3 (small floors `2 ≤ p ≤ 15`) -/

private def fwdExps : List (Nat × Nat) :=
  [(2,5),(3,6),(4,7),(5,9),(6,10),(7,11),(8,12),(9,14),(10,15),(11,16),(12,17),(13,18),(14,19),(15,21)]

private theorem fwd_checks :
    fwdExps.all (fun (p, j) => fwdOk (2 ^ p) ((2 ^ p) ^ 3) 0 (2 ^ j) (2 ^ p)) = true := by
  native_decide

theorem fwd_ret_small (p : Nat) (h2 : 2 ≤ p) (h15 : p ≤ 15) :
    ∃ j, j ≤ (if p = 5 then 9 else 21) ∧ FwdRet 0 (2 ^ p) ((2 ^ p) ^ 3) j := by
  have hmem : ∃ j, j ≤ (if p = 5 then 9 else 21) ∧ (p, j) ∈ fwdExps := by
    rcases (show p=2∨p=3∨p=4∨p=5∨p=6∨p=7∨p=8∨p=9∨p=10∨p=11∨p=12∨p=13∨p=14∨p=15 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨5, by decide, by decide⟩
    · exact ⟨6, by decide, by decide⟩
    · exact ⟨7, by decide, by decide⟩
    · exact ⟨9, by decide, by decide⟩
    · exact ⟨10, by decide, by decide⟩
    · exact ⟨11, by decide, by decide⟩
    · exact ⟨12, by decide, by decide⟩
    · exact ⟨14, by decide, by decide⟩
    · exact ⟨15, by decide, by decide⟩
    · exact ⟨16, by decide, by decide⟩
    · exact ⟨17, by decide, by decide⟩
    · exact ⟨18, by decide, by decide⟩
    · exact ⟨19, by decide, by decide⟩
    · exact ⟨21, by decide, by decide⟩
  obtain ⟨j, hle, hj⟩ := hmem
  have hok := List.all_eq_true.mp fwd_checks (p, j) hj
  have hM : (2 ^ p) ^ 3 < 2 ^ 64 := by
    rw [← Nat.pow_mul]; have := pow2_mono (show p * 3 ≤ 45 by omega)
    have : (2 : Nat) ^ 45 < 2 ^ 64 := by decide
    omega
  exact ⟨j, hle, fwdOk_ret (2 ^ p) ((2 ^ p) ^ 3) j hM hok⟩

theorem asc_small (p : Nat) (h2 : 2 ≤ p) (h15 : p ≤ 15) :
    ∀ i, ascRun (2 ^ p) i ≤ (2 ^ p) ^ 3 :=
  let ⟨_, _, hr⟩ := fwd_ret_small p h2 h15; hr.all

theorem asc_params (p : Nat) (hp : 16 ≤ p) :
    ∃ p', 2 ≤ p' ∧ p' + 1 ≤ p ∧ 3 * p < 2 ^ p' ∧ 7 * p' + 4 ≤ 3 * p := by
  have h1 := @Nat.lt_log2_self (3 * p)
  have h2 := Nat.log2_self_le (show 3 * p ≠ 0 by omega)
  generalize Nat.log2 (3 * p) = q at h1 h2
  have hq5 : 5 ≤ q := by
    rcases Nat.lt_or_ge q 5 with h | h
    · have := pow2_mono (show q + 1 ≤ 5 by omega)
      have : (2 : Nat) ^ 5 = 32 := by decide
      omega
    · exact h
  have hqp : q + 2 < p := by
    rcases Nat.lt_or_ge q (p - 2) with h | h
    · omega
    · have := pow2_mono h; have := lin_le_pow_from 10 32 10 (by decide) (by decide) (p - 2) (by omega); omega
  refine ⟨q + 1, by omega, by omega, h1, ?_⟩
  rcases Nat.lt_or_ge q 6 with _ | hq6
  · omega
  · have := lin_le_pow_from 7 11 6 (by decide) (by decide) q hq6; omega

end Cand
end DR

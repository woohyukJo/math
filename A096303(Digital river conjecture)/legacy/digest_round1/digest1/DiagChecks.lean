/-
  Digest 1 — Finite checks (`native_decide`: adds `Lean.ofReduceBool`) and the
  large-carry pivot proof (`k ≥ 4096`) establishing `carry_gap` for all `k ≥ 32`.
-/
import Diag
import Tables

namespace DR
namespace Cand

/-! ## Finite checks -/

theorem carry_all : ∀ k, 32 ≤ k → k < 4096 → CarryGap k :=
  carryAll_sound 32 4064 (by decide) (by native_decide)

theorem early_all : ∀ i (x : Nat), 1 ≤ i → i ≤ 6 → x < i → EarlyExit i x :=
  earlyOk_sound (by native_decide)

theorem inv_table : ∀ t (x : Nat), 56 ≤ t → t < 64 → x < 128 →
    (diagStep t x ∈ predSet (t + 1) ↔ (x : Int) ∈ predSet t) :=
  invOk_sound (by native_decide)

theorem short_all : ∀ k u z, 1 ≤ k → k ≤ 31 → 1 ≤ u → u ≤ k → u ≤ 2 ^ k → z ≤ k → z < 2 ^ k →
    ((2 ^ k - u + 1 : Nat) : Int) ≤ diagStep (2 ^ k - u) ((2 ^ k + z : Nat) : Int) ∨
    (3 ≤ k ∧ ShortPass k (2 ^ k) (k = 6 ∧ u = 1 ∧ z = 0) (2 ^ k - u + 1)
      (diagStep (2 ^ k - u) ((2 ^ k + z : Nat) : Int))) :=
  shortOk_sound (by native_decide)

theorem cap_16 : CapLeaf 16 := capOk_sound 16 (by decide) (by native_decide)
theorem cap_17 : CapLeaf 17 := capOk_sound 17 (by decide) (by native_decide)

/-! ## Large carries `k ≥ 4096` (Lemma 4, pivot argument) -/

theorem carry_dom (k D Q a d H B n : Nat) (hQ : Q = 1 ∨ Q = 3) (hD : D = Q * 2 ^ a)
    (hkD : k ≤ D) (hDd : D ≤ 2 ^ (d + 1)) (hdH : d ≤ H) (hB : RevBound 1 H B) (hBa : B < 2 ^ a) :
    ∀ j (R M : Int) (Y : Nat), j ≤ 2 ^ n → R - 1 - D ≤ Y → Y ≤ runW 1 H n (2 ^ n - j) H →
      R ≤ 1 + D + B → M ≤ 1 + D + B →
      (carryFrom G k j R M).1 ≤ 1 + D + B ∧ (carryFrom G k j R M).2 ≤ 1 + D + B := by
  have hQ1 : 1 ≤ Q := by omega
  have hsQ : s2 Q ≤ 2 := by rcases hQ with rfl | rfl <;> simp [s2_one, s2_three]
  have hsD : s2 (Q * 2 ^ a) = s2 Q := by simpa [s2_zero] using s2_prefix Q a 0 (Nat.two_pow_pos a)
  have hDpos : 1 ≤ D := by rw [hD]; exact Nat.mul_le_mul hQ1 (Nat.two_pow_pos a)
  have hGD : G (D - 1) ≤ D - 1 + (d + 1) := G_le_add (D - 1) (d + 1) (by omega)
  intro j; induction j with
  | zero => intro _ _ _ _ _ _ hR hM; exact ⟨hR, hM⟩
  | succ j ih =>
    intro R M Y hj he hYF hR hM
    simp only [carryFrom]
    have hF : runW 1 H n (2 ^ n - j) H = cmpStep 1 H j (runW 1 H n (2 ^ n - (j + 1)) H) := by
      rw [show 2 ^ n - j = (2 ^ n - (j + 1)) + 1 by omega]; simp only [runW]
      rw [show 2 ^ n - 1 - (2 ^ n - (j + 1)) = j by omega]
    have hY' : cmpStep 1 H j Y ≤ runW 1 H n (2 ^ n - j) H := by
      rw [hF]; exact cmpStep_mono (Int.le_refl _) (Nat.le_refl _) hYF
    have hFB := hB n (2 ^ n - j) (by omega)
    have hFB0 := hB n (2 ^ n - (j + 1)) (by omega)
    have hYge := cmpStep_ge 1 H j Y
    have key : carryStep G k j R - 1 - D ≤ cmpStep 1 H j Y := by
      unfold carryStep cmpStep
      by_cases hlow : (R - 1).toNat < D
      · have := G_mono (show (R - 1).toNat ≤ D - 1 by omega); omega
      · have hx : (R - 1).toNat - D ≤ Y := by omega
        have hp := pivot Q a ((R - 1).toNat - D) hQ1 (by omega)
        rw [← hD, show D + ((R - 1).toNat - D) = (R - 1).toNat by omega] at hp
        rw [hD, hsD, ← hD] at hp
        have := G_mono hx; omega
    exact ih _ _ _ (by omega) key hY' (by omega) (by omega)

theorem carry_bound (k d : Nat) (hd12 : 12 ≤ d) (hdk : 2 ^ d ≤ k) :
    ∃ B, RevBound 1 (d + 4) B ∧ 8 * B ≤ k := by
  by_cases h1 : d + 4 ≤ 128
  · refine ⟨512, rev_128_1.floor_mono h1, ?_⟩
    have := pow2_mono hd12
    have : (2 : Nat) ^ 12 = 4096 := by decide
    omega
  · by_cases h2 : d + 4 ≤ 2 ^ 63
    · refine ⟨max 8192 (2 * (d + 4)) + 4096, revlem_mid (d + 4) (by omega) h2, ?_⟩
      have := pow2_mono (show 68 ≤ d by omega)
      have : (2 : Nat) ^ 68 = 295147905179352825856 := by decide
      have : (2 : Nat) ^ 63 = 9223372036854775808 := by decide
      omega
    · refine ⟨2 ^ ((d + 4) / 4), revlem_large 1 (d + 4) (by omega) (by decide), ?_⟩
      have h3 : 8 * 2 ^ ((d + 4) / 4) = 2 ^ ((d + 4) / 4 + 3) := by rw [Nat.pow_add]; omega
      have : (2 : Nat) ^ 63 = 9223372036854775808 := by decide
      rw [h3]; exact Nat.le_trans (pow2_mono (by omega)) hdk

theorem carry_large (k : Nat) (hk : 4096 ≤ k) : CarryGap k := by
  have h1 := Nat.log2_self_le (show k ≠ 0 by omega)
  have h2 := @Nat.lt_log2_self k
  generalize Nat.log2 k = d at h1 h2
  have hd12 : 12 ≤ d := by
    rcases Nat.lt_or_ge d 12 with h | h
    · have := pow2_mono (show d + 1 ≤ 12 by omega)
      have : (2 : Nat) ^ 12 = 4096 := by decide
      omega
    · exact h
  have hp1 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; omega
  have hpd : 2 ^ d = 2 * 2 ^ (d - 1) := pow2_pred (by omega)
  obtain ⟨B, hB, hBk⟩ := carry_bound k d hd12 h1
  obtain ⟨Q, a, hQ, hkD, hD15, hDd, hBa⟩ : ∃ Q a, (Q = 1 ∨ Q = 3) ∧ k ≤ Q * 2 ^ a ∧
      2 * (Q * 2 ^ a) ≤ 3 * k ∧ Q * 2 ^ a ≤ 2 ^ (d + 1) ∧ B < 2 ^ a := by
    by_cases hc : k ≤ 3 * 2 ^ (d - 1)
    · exact ⟨3, d - 1, Or.inr rfl, hc, by omega, by omega, by omega⟩
    · exact ⟨1, d + 1, Or.inl rfl, by omega, by omega, by omega, by omega⟩
  have hn : k + 16 ≤ 2 ^ (k + 16) := Nat.le_of_lt (lt_two_pow' _)
  have hH := runW_ge 1 (d + 4) (k + 16) (2 ^ (k + 16) - (k + 16)) (d + 4) (Nat.le_refl _)
  obtain ⟨hR, hM⟩ := carry_dom k (Q * 2 ^ a) Q a d (d + 4) B (k + 16) hQ rfl hkD hDd (by omega)
    hB hBa (k + 16) 0 0 (d + 4) hn (by omega) hH (by omega) (by omega)
  unfold CarryGap; generalize carryFrom G k (k + 16) 0 0 = p at hR hM
  have hbits : bitsI p.2 ≤ d + 3 := by
    unfold bitsI
    have := log2_lt_of_lt p.2.toNat (d + 3) (by omega) (by
      have : 2 ^ (d + 3) = 8 * 2 ^ d := by rw [Nat.pow_add]; omega
      omega)
    omega
  have := lin_le_pow_from 10 32 10 (by decide) (by decide) d (by omega)
  exact ⟨by omega, by omega⟩

/-- **Eq. `gap` for every `k ≥ 32`.** -/
theorem carry_gap (k : Nat) (hk : 32 ≤ k) : CarryGap k :=
  if h : k < 4096 then carry_all k hk h else carry_large k (by omega)

end Cand
end DR

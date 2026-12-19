/-
  A096303 proof candidate, Section 3: the finite checks `carry`, `early`, the inverse table
  and `cap` of `verify.py`, run by `native_decide` (adds the axiom `Lean.ofReduceBool`).
-/
import DRDiag
import DRTables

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

/-- **`short`.** Small carries `k < 32`: after a loss the local run reaches a checkpoint by
    `C + 5` inside the two blocks with lag `≤ 36`, except `k = 6`, `(64, 60)` from `u = 1, z = 0`. -/
theorem short_all : ∀ k u z, 1 ≤ k → k ≤ 31 → 1 ≤ u → u ≤ k → u ≤ 2 ^ k → z ≤ k → z < 2 ^ k →
    ((2 ^ k - u + 1 : Nat) : Int) ≤ diagStep (2 ^ k - u) ((2 ^ k + z : Nat) : Int) ∨
    (3 ≤ k ∧ ShortPass k (2 ^ k) (k = 6 ∧ u = 1 ∧ z = 0) (2 ^ k - u + 1)
      (diagStep (2 ^ k - u) ((2 ^ k + z : Nat) : Int))) :=
  shortOk_sound (by native_decide)

/-- **`cap`.** The capped leaf bound at `k = 16, 17`. -/
theorem cap_16 : CapLeaf 16 := capOk_sound 16 (by decide) (by native_decide)
theorem cap_17 : CapLeaf 17 := capOk_sound 17 (by decide) (by native_decide)

/-! ## Large carries `k ≥ 4096` (Lemma 4, pivot argument) -/

theorem s2_one : s2 1 = 1 := by
  have := s2_odd 0; simpa [s2_zero] using this

theorem s2_three : s2 3 = 2 := by
  have := s2_odd 1; rw [s2_one] at this; simpa using this

/-- **Large carries: domination.** Write `R − 1 = D + x` with the pivot `D = Q·2^a`, `Q ∈ {1, 3}`.
    The excess `R − 1 − D` of eq. `R` is dominated by the reverse process at floor `H ≥ d`
    (`D ≤ 2^(d+1)`) and coefficient 1, run on the same clocks; the latter is bounded by `B`. -/
theorem carry_dom (k D Q a d H B n : Nat) (hQ : Q = 1 ∨ Q = 3) (hD : D = Q * 2 ^ a)
    (hkD : k ≤ D) (hDd : D ≤ 2 ^ (d + 1)) (hdH : d ≤ H) (hB : RevBound 1 H B) (hBa : B < 2 ^ a) :
    ∀ j (R M : Int) (Y : Nat), j ≤ 2 ^ n → R - 1 - D ≤ Y → Y ≤ runW 1 H n (2 ^ n - j) H →
      R ≤ 1 + D + B → M ≤ 1 + D + B →
      (carryFrom G k j R M).1 ≤ 1 + D + B ∧ (carryFrom G k j R M).2 ≤ 1 + D + B := by
  have hQ1 : 1 ≤ Q := by omega
  have hsQ : s2 Q ≤ 2 := by rcases hQ with rfl | rfl <;> simp [s2_one, s2_three]
  have hsD : s2 (Q * 2 ^ a) = s2 Q := by
    have := s2_prefix Q a 0 (Nat.two_pow_pos a); simpa [s2_zero] using this
  have hpa := Nat.two_pow_pos a
  have hDpos : 1 ≤ D := by rw [hD]; exact Nat.mul_le_mul hQ1 hpa
  have hGD : G (D - 1) ≤ D - 1 + (d + 1) := G_le_add (D - 1) (d + 1) (by omega)
  intro j
  induction j with
  | zero => intro R M Y _ _ _ hR hM; exact ⟨hR, hM⟩
  | succ j ih =>
    intro R M Y hj he hYF hR hM
    simp only [carryFrom]
    -- the comparison process advances one clock
    have hF : runW 1 H n (2 ^ n - j) H = revStep 1 H j (runW 1 H n (2 ^ n - (j + 1)) H) := by
      rw [show 2 ^ n - j = (2 ^ n - (j + 1)) + 1 by omega]
      simp only [runW]
      rw [show 2 ^ n - 1 - (2 ^ n - (j + 1)) = j by omega]
    have hY' : revStep 1 H j Y ≤ runW 1 H n (2 ^ n - j) H := by
      rw [hF]; exact revStep_mono (Int.le_refl _) hYF
    have hFB := hB n (2 ^ n - j) (by omega)
    have hFB0 := hB n (2 ^ n - (j + 1)) (by omega)
    have hYge := revStep_ge 1 H j Y
    -- the new excess is at most the new comparison value
    have key : carryStep G k j R - 1 - D ≤ revStep 1 H j Y := by
      unfold carryStep revStep
      by_cases hlow : (R - 1).toNat < D
      · have := G_mono (show (R - 1).toNat ≤ D - 1 by omega)
        omega
      · have hx : (R - 1).toNat - D ≤ Y := by omega
        have hxa : (R - 1).toNat - D < 2 ^ a := by omega
        have hp := pivot Q a ((R - 1).toNat - D) hQ1 hxa
        rw [← hD, show D + ((R - 1).toNat - D) = (R - 1).toNat by omega] at hp
        rw [hD] at hp
        rw [hsD] at hp
        rw [← hD] at hp
        have hGx := G_mono hx
        omega
    exact ih _ _ _ (by omega) key hY' (by omega) (by omega)

theorem log2_lt_of_lt (x w : Nat) (hw : 1 ≤ w) (h : x < 2 ^ w) : Nat.log2 x < w := by
  by_cases hx : x = 0
  · subst hx; simp [Nat.log2_zero]; omega
  · have h1 := Nat.log2_self_le hx
    rcases Nat.lt_or_ge (Nat.log2 x) w with h2 | h2
    · exact h2
    · have := Nat.pow_le_pow_right (show 0 < 2 by decide) h2; omega

/-- A floor-`H` comparison bound `B` with `8B ≤ k`, for `H = ⌊log₂ k⌋ + 4`. -/
theorem carry_bound (k d : Nat) (hd12 : 12 ≤ d) (hdk : 2 ^ d ≤ k) :
    ∃ B, RevBound 1 (d + 4) B ∧ 8 * B ≤ k := by
  have pw := fun (a c : Nat) (h : a ≤ c) => Nat.pow_le_pow_right (show 0 < 2 by decide) h
  by_cases h1 : d + 4 ≤ 128
  · refine ⟨512, rev_128_1.floor_mono h1, ?_⟩
    have := pw 12 d hd12
    have : (2 : Nat) ^ 12 = 4096 := by decide
    omega
  · by_cases h2 : d + 4 ≤ 2 ^ 63
    · refine ⟨max 8192 (2 * (d + 4)) + 4096, revlem_mid (d + 4) (by omega) h2, ?_⟩
      have := pw 68 d (by omega)
      have : (2 : Nat) ^ 68 = 295147905179352825856 := by decide
      have : (2 : Nat) ^ 63 = 9223372036854775808 := by decide
      omega
    · refine ⟨2 ^ ((d + 4) / 4), revlem_large 1 (d + 4) (by omega) (by decide), ?_⟩
      have h3 : 8 * 2 ^ ((d + 4) / 4) = 2 ^ ((d + 4) / 4 + 3) := by
        rw [Nat.pow_add]; omega
      have : (2 : Nat) ^ 63 = 9223372036854775808 := by decide
      rw [h3]
      exact Nat.le_trans (pw _ d (by omega)) hdk

/-- **Eq. `gap` for `k ≥ 4096`** (pivot argument of Lemma 4). -/
theorem carry_large (k : Nat) (hk : 4096 ≤ k) : CarryGap k := by
  have h1 := Nat.log2_self_le (show k ≠ 0 by omega)
  have h2 := @Nat.lt_log2_self k
  generalize Nat.log2 k = d at h1 h2
  have pw := fun (a c : Nat) (h : a ≤ c) => Nat.pow_le_pow_right (show 0 < 2 by decide) h
  have hd12 : 12 ≤ d := by
    rcases Nat.lt_or_ge d 12 with h | h
    · have := pw (d + 1) 12 (by omega)
      have : (2 : Nat) ^ 12 = 4096 := by decide
      omega
    · exact h
  have hp1 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; omega
  have hpd : 2 ^ d = 2 * 2 ^ (d - 1) := by
    have e : d = (d - 1) + 1 := by omega
    conv => lhs; rw [e]
    rw [Nat.pow_succ]; omega
  obtain ⟨B, hB, hBk⟩ := carry_bound k d hd12 h1
  -- the pivot D = Q·2^a ∈ [k, 1.5k]
  obtain ⟨Q, a, hQ, hkD, hD15, hDd, hBa⟩ : ∃ Q a, (Q = 1 ∨ Q = 3) ∧ k ≤ Q * 2 ^ a ∧
      2 * (Q * 2 ^ a) ≤ 3 * k ∧ Q * 2 ^ a ≤ 2 ^ (d + 1) ∧ B < 2 ^ a := by
    by_cases hc : k ≤ 3 * 2 ^ (d - 1)
    · exact ⟨3, d - 1, Or.inr rfl, hc, by omega, by omega, by omega⟩
    · exact ⟨1, d + 1, Or.inl rfl, by omega, by omega, by omega, by omega⟩
  have hn : k + 16 ≤ 2 ^ (k + 16) := Nat.le_of_lt (lt_two_pow' _)
  have hH := runW_ge 1 (d + 4) (k + 16) (2 ^ (k + 16) - (k + 16)) (d + 4) (Nat.le_refl _)
  obtain ⟨hR, hM⟩ := carry_dom k (Q * 2 ^ a) Q a d (d + 4) B (k + 16) hQ rfl hkD hDd (by omega)
    hB hBa (k + 16) 0 0 (d + 4) hn (by omega) hH (by omega) (by omega)
  unfold CarryGap
  generalize carryFrom G k (k + 16) 0 0 = p at hR hM
  have hMk : p.2 < 4 * k := by omega
  have hbits : bitsI p.2 ≤ d + 3 := by
    unfold bitsI
    have := log2_lt_of_lt p.2.toNat (d + 3) (by omega) (by
      have : 2 ^ (d + 3) = 8 * 2 ^ d := by rw [Nat.pow_add]; omega
      omega)
    omega
  have hlin := lin_le_pow d (by omega)
  exact ⟨hMk, by omega⟩

/-- **Eq. `gap` for every `k ≥ 32`.** -/
theorem carry_gap (k : Nat) (hk : 32 ≤ k) : CarryGap k :=
  if h : k < 4096 then carry_all k hk h else carry_large k (by omega)

end Cand
end DR

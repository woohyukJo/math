/-
  A096303, round 3, §6: eq. `gap` of Lemma 4 for every `k ≥ 9`, without the `carry` table.

  With `x = max(0, R − 1)` the update of eq. `R` is `x' = max(0, max(k − 3, G(x) − 1) − s(j))`.
  For `D = 2^d`, `k ≤ D + H + 3`, `d ≤ H + 2`, eq. (1) gives `x ≤ D + z ⇒ x' ≤ D + max(H, G(z) − s(j))`:
  the excess over `D` is dominated by the coefficient-0 reverse process at floor `H`
  (`carry_follow`). One comparison bound per range of `k` then suffices:
  `(H, U) = (17, 24)` for `20 ≤ k ≤ 52`, `(36, 61)` for `53 ≤ k ≤ 103`, `(132, 157)` up to `2^40`.
  Small `9 ≤ k ≤ 19` use `G(h − 4) ≤ h − 2` (`carry_small`); `k ≥ 2^40` the pivot argument.
-/
import DRDiag
import DRBarrier

namespace DR
namespace Cand

theorem s2_one : s2 1 = 1 := by
  have := s2_odd 0; simpa [s2_zero] using this

theorem s2_three : s2 3 = 2 := by
  have := s2_odd 1; rw [s2_one] at this; simpa using this

theorem log2_lt_of_lt (x w : Nat) (hw : 1 ≤ w) (h : x < 2 ^ w) : Nat.log2 x < w := by
  by_cases hx : x = 0
  · subst hx; simp [Nat.log2_zero]; omega
  · have h1 := Nat.log2_self_le hx
    rcases Nat.lt_or_ge (Nat.log2 x) w with h2 | h2
    · exact h2
    · have := Nat.pow_le_pow_right (show 0 < 2 by decide) h2; omega

theorem bitsI_le (M : Int) (w : Nat) (hw : 1 ≤ w) (h : M < (2 ^ w : Nat)) : bitsI M ≤ w := by
  unfold bitsI
  have := Nat.two_pow_pos w
  have := log2_lt_of_lt M.toNat w hw (by omega)
  omega

/-! ## Domination by a coefficient-0 process -/

theorem carry_follow (k d D H U n : Nat) (hD : D = 2 ^ d) (hU : RevBound 0 H U)
    (hkD : k ≤ D + H + 3) (hdH : d ≤ H + 2) :
    ∀ j (R M : Int) (Y : Nat), j ≤ 2 ^ n → R - 1 - (D : Int) ≤ Y →
      Y ≤ runW 0 H n (2 ^ n - j) H →
      R ≤ 1 + (D : Int) + U → M ≤ 1 + (D : Int) + U →
      (carryFrom G k j R M).1 ≤ 1 + (D : Int) + U ∧ (carryFrom G k j R M).2 ≤ 1 + (D : Int) + U := by
  intro j
  induction j with
  | zero => intro R M Y _ _ _ hR hM; exact ⟨hR, hM⟩
  | succ j ih =>
    intro R M Y hj he hYF hR hM
    simp only [carryFrom]
    have hF : runW 0 H n (2 ^ n - j) H = revStep 0 H j (runW 0 H n (2 ^ n - (j + 1)) H) := by
      rw [show 2 ^ n - j = (2 ^ n - (j + 1)) + 1 by omega]
      simp only [runW]
      rw [show 2 ^ n - 1 - (2 ^ n - (j + 1)) = j by omega]
    have hY' : revStep 0 H j Y ≤ runW 0 H n (2 ^ n - j) H := by
      rw [hF]; exact revStep_mono (Int.le_refl _) hYF
    have hFB := hU n (2 ^ n - j) (by omega)
    have key : carryStep G k j R - 1 - (D : Int) ≤ revStep 0 H j Y := by
      have hx : (R - 1).toNat ≤ D + Y := by omega
      have h1 := G_mono hx
      have h2 := G_pow_add_le d Y
      rw [← hD] at h2
      unfold carryStep revStep
      omega
    exact ih _ _ _ (by omega) key hY' (by omega) (by omega)

/-- Eq. `gap` from one comparison bound `R₀(H) ≤ U` and a pivot `2^d`. -/
theorem carry_mid (k d H U w : Nat) (hU : RevBound 0 H U) (hkD : k ≤ 2 ^ d + H + 3)
    (hdH : d ≤ H + 2) (hw : 1 ≤ w) (hMw : 1 + 2 ^ d + U < 2 ^ w) (hM4 : 1 + 2 ^ d + U < 4 * k)
    (hgap : 1 + 2 ^ d + U + 2 * w + 4 ≤ 2 * k) : CarryGap k := by
  have hn : k + 16 ≤ 2 ^ (k + 16) := Nat.le_of_lt (lt_two_pow' _)
  have hH := runW_ge 0 H (k + 16) (2 ^ (k + 16) - (k + 16)) H (Nat.le_refl _)
  generalize hD : 2 ^ d = D at hkD hMw hM4 hgap
  obtain ⟨hR, hM⟩ := carry_follow k d D H U (k + 16) hD.symm hU hkD hdH (k + 16) 0 0 H hn
    (by omega) hH (by omega) (by omega)
  have hM0 := carryFrom_M_ge G k (k + 16) 0 0
  unfold CarryGap
  generalize carryFrom G k (k + 16) 0 0 = p at hR hM hM0
  generalize hW : 2 ^ w = W at hMw
  have hb := bitsI_le p.2 w hw (by rw [hW]; omega)
  exact ⟨by omega, by omega⟩

/-- Eq. `gap` for small `k ≤ h` with `G(h − 4) ≤ h − 2`: `R ≤ h − 3` while the cost is positive. -/
theorem carry_small (k h w : Nat) (hk : k ≤ h) (h4 : 4 ≤ h) (hG : G (h - 4) ≤ h - 2)
    (hw : 1 ≤ w) (hMw : h - 2 < 2 ^ w) (hgap : h - 2 + 2 * w + 4 ≤ 2 * k) :
    CarryGap k := by
  have inv : ∀ j (R M : Int), R ≤ h - 3 → M ≤ h - 2 →
      (carryFrom G k (j + 1) R M).1 ≤ h - 2 ∧ (carryFrom G k (j + 1) R M).2 ≤ h - 2 := by
    intro j
    induction j with
    | zero =>
      intro R M hR hM
      have := G_mono (show (R - 1).toNat ≤ h - 4 by omega)
      have hc : carryStep G k 0 R ≤ h - 2 := by unfold carryStep; rw [s2_zero]; omega
      exact ⟨hc, show max M (carryStep G k 0 R) ≤ h - 2 by omega⟩
    | succ j ih =>
      intro R M hR hM
      rw [show j + 1 + 1 = (j + 1) + 1 from rfl]
      simp only [carryFrom]
      have := G_mono (show (R - 1).toNat ≤ h - 4 by omega)
      have hs := s2_pos (j + 1) (by omega)
      have hst : carryStep G k (j + 1) R ≤ h - 3 := by unfold carryStep; omega
      exact ih _ _ hst (by omega)
  have hM0 := carryFrom_M_ge G k (k + 16) 0 0
  obtain ⟨hR, hM⟩ := inv (k + 15) 0 0 (by omega) (by omega)
  unfold CarryGap
  rw [show k + 16 = (k + 15) + 1 from rfl]
  generalize carryFrom G k ((k + 15) + 1) 0 0 = p at hR hM hM0
  have hb := bitsI_le p.2 w hw (by omega)
  exact ⟨by omega, by omega⟩

/-! ## Large carries `k ≥ 2^40` (Lemma 4, pivot argument) -/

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

/-- A floor-`H` comparison bound `B` with `8B ≤ k`, for `H = ⌊log₂ k⌋ + 4`, `k ≥ 2^40`. -/
theorem carry_bound (k d : Nat) (hd40 : 40 ≤ d) (hdk : 2 ^ d ≤ k) :
    ∃ B, RevBound 1 (d + 4) B ∧ 8 * B ≤ k := by
  have pw := fun (a c : Nat) (h : a ≤ c) => Nat.pow_le_pow_right (show 0 < 2 by decide) h
  by_cases h1 : d + 4 ≤ 132
  · refine ⟨2 ^ 34, rev_1_132.floor_mono h1, ?_⟩
    have := pw 37 d (by omega)
    have : (2 : Nat) ^ 37 = 8 * 2 ^ 34 := by decide
    omega
  · by_cases h2 : d + 4 ≤ 2 ^ 63 + 132
    · refine ⟨2 ^ 63 + 2 ^ 112, rev_mid (d + 4) h2, ?_⟩
      have := pw 129 d (by omega)
      have : 8 * (2 ^ 63 + 2 ^ 112) ≤ (2 : Nat) ^ 129 := by decide
      omega
    · refine ⟨2 ^ ((d + 4) / 4), revlem_large 1 (d + 4) (by omega) (by decide), ?_⟩
      have h3 : 8 * 2 ^ ((d + 4) / 4) = 2 ^ ((d + 4) / 4 + 3) := by
        rw [Nat.pow_add]; omega
      have : (2 : Nat) ^ 63 = 9223372036854775808 := by decide
      rw [h3]
      exact Nat.le_trans (pw _ d (by omega)) hdk

/-- **Eq. `gap` for `k ≥ 2^40`** (pivot argument of Lemma 4). -/
theorem carry_large (k : Nat) (hk : 2 ^ 40 ≤ k) : CarryGap k := by
  have h1 := Nat.log2_self_le (show k ≠ 0 by omega)
  have h2 := @Nat.lt_log2_self k
  generalize Nat.log2 k = d at h1 h2
  have pw := fun (a c : Nat) (h : a ≤ c) => Nat.pow_le_pow_right (show 0 < 2 by decide) h
  have hd12 : 40 ≤ d := by
    rcases Nat.lt_or_ge d 40 with h | h
    · have := pw (d + 1) 40 (by omega)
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


/-! ## Every `k ≥ 9` -/

theorem carry_range_17 (k : Nat) (h1 : 20 ≤ k) (h2 : k ≤ 52) : CarryGap k := by
  have m := fun d w => carry_mid k d 17 24 w rev_0_17
  have e : ∀ d : Nat, d ≤ 5 → 2 ^ d = [1, 2, 4, 8, 16, 32].getD d 0 := by decide
  by_cases a : k ≤ 21; · exact m 0 5 (by simp; omega) (by decide) (by decide) (by decide) (by simp; omega) (by simp; omega)
  by_cases a : k ≤ 22; · exact m 1 5 (by simp; omega) (by decide) (by decide) (by decide) (by simp; omega) (by simp; omega)
  by_cases a : k ≤ 24; · exact m 2 5 (by simp; omega) (by decide) (by decide) (by decide) (by simp; omega) (by simp; omega)
  by_cases a : k ≤ 28; · exact m 3 6 (by simp; omega) (by decide) (by decide) (by decide) (by simp; omega) (by simp; omega)
  by_cases a : k ≤ 36; · exact m 4 6 (by simp; omega) (by decide) (by decide) (by decide) (by simp; omega) (by simp; omega)
  exact m 5 6 (by simp; omega) (by decide) (by decide) (by decide) (by simp; omega) (by simp; omega)

theorem carry_range_36 (k : Nat) (h1 : 53 ≤ k) (h2 : k ≤ 103) : CarryGap k := by
  have m := fun d w => carry_mid k d 36 61 w rev_0_36
  by_cases a : k ≤ 55; · exact m 4 7 (by simp; omega) (by decide) (by decide) (by decide) (by simp; omega) (by simp; omega)
  by_cases a : k ≤ 71; · exact m 5 7 (by simp; omega) (by decide) (by decide) (by decide) (by simp; omega) (by simp; omega)
  exact m 6 7 (by simp; omega) (by decide) (by decide) (by decide) (by simp; omega) (by simp; omega)

theorem carry_range_132 (k : Nat) (h1 : 104 ≤ k) (h2 : k < 2 ^ 40) : CarryGap k := by
  by_cases a : k ≤ 136
  · exact carry_mid k 0 132 157 8 rev_0_132 (by simp; omega) (by decide) (by decide) (by decide)
      (by simp; omega) (by simp; omega)
  obtain ⟨b, hb1, hXb, hbX⟩ := pow2_above (k - 135) (by omega)
  have hb41 : b ≤ 41 := by
    rcases Nat.lt_or_ge 41 b with h | h
    · have := pow2_mono (show 41 ≤ b - 1 by omega)
      have : (2 : Nat) ^ 41 = 2 * 2 ^ 40 := by decide
      omega
    · exact h
  have hpb : 2 ^ (b + 8) = 256 * 2 ^ b := by rw [Nat.pow_add]; omega
  have hpb1 : 2 ^ b = 2 * 2 ^ (b - 1) := by
    have e : b = (b - 1) + 1 := by omega
    conv => lhs; rw [e]
    rw [Nat.pow_succ]; omega
  exact carry_mid k b 132 157 (b + 8) rev_0_132 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)

/-- **Eq. `gap` for every `k ≥ 9`.** -/
theorem carry_gap (k : Nat) (hk : 9 ≤ k) : CarryGap k := by
  have g := fun x v (h : Gc x = v) => G_val x v h
  by_cases a : k ≤ 9
  · exact carry_small k 9 3 (by omega) (by decide) (Nat.le_of_eq (g 5 7 (by decide +kernel)))
      (by decide) (by decide) (by omega)
  by_cases a : k ≤ 10
  · exact carry_small k 10 4 (by omega) (by decide) (Nat.le_of_eq (g 6 8 (by decide +kernel)))
      (by decide) (by decide) (by omega)
  by_cases a : k ≤ 12
  · exact carry_small k 12 4 (by omega) (by decide) (Nat.le_of_eq (g 8 10 (by decide +kernel)))
      (by decide) (by decide) (by omega)
  by_cases a : k ≤ 16
  · exact carry_small k 16 4 (by omega) (by decide) (Nat.le_of_eq (g 12 14 (by decide +kernel)))
      (by decide) (by decide) (by omega)
  by_cases a : k ≤ 19
  · exact carry_small k 22 5 (by omega) (by decide) (Nat.le_of_eq (g 18 20 (by decide +kernel)))
      (by decide) (by decide) (by omega)
  by_cases a : k ≤ 52; · exact carry_range_17 k (by omega) a
  by_cases a : k ≤ 103; · exact carry_range_36 k (by omega) a
  by_cases a : k < 2 ^ 40; · exact carry_range_132 k (by omega) a
  exact carry_large k (by omega)

end Cand
end DR

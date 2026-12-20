/-
  Digest 1 — Shared initial reduction (Section 4) and the sorry-free base case `descent_base`.
-/
import BaseLib

namespace DR
namespace Cand

/-! ## Shared initial reduction for `K = 2^k`, `k ≥ 10` -/

theorem init_params (k : Nat) (hk : 10 ≤ k) :
    10 * (k + 3) + 1 < 2 ^ k / 4 ∧
    (8 * 2 ^ k) ^ 10 < (2 ^ k / 8) * 2 ^ (2 ^ k / 8) ∧
    20 * 2 ^ k ≤ (8 * 2 ^ k) ^ 10 := by
  have hK4 : 2 ^ k = 4 * (2 ^ k / 4) := by
    have h1 := pow2_pred (show 1 ≤ k by omega)
    have h2 : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
      rw [pow2_pred (show 1 ≤ k - 1 by omega), show k - 1 - 1 = k - 2 by omega]
    omega
  have hK8 : 2 ^ k = 8 * (2 ^ k / 8) ∧ 2 ^ k / 8 = 2 ^ (k - 3) := by
    have h1 := pow2_pred (show 1 ≤ k by omega)
    have h2 : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
      rw [pow2_pred (show 1 ≤ k - 1 by omega), show k - 1 - 1 = k - 2 by omega]
    have h3 : 2 ^ (k - 2) = 2 * 2 ^ (k - 3) := by
      rw [pow2_pred (show 1 ≤ k - 2 by omega), show k - 2 - 1 = k - 3 by omega]
    omega
  have h1 : 10 * (k + 3) + 1 < 2 ^ k / 4 := by
    have := lin_le_pow_from 40 125 10 (by decide) (by decide) k hk; omega
  have h2 : (8 * 2 ^ k) ^ 10 < (2 ^ k / 8) * 2 ^ (2 ^ k / 8) := by
    have hlin := lin_le_pow_from 72 272 10 (by decide) (by decide) k hk
    have he1 : 8 * 2 ^ k = 2 ^ (k + 3) := by rw [Nat.pow_add]; omega
    have he2 : (2 ^ (k + 3)) ^ 10 = 2 ^ (10 * k + 30) := by
      rw [← Nat.pow_mul]; congr 1; omega
    have hpow : 2 ^ (10 * k + 30) < 2 ^ (k - 3 + 2 ^ k / 8) := by
      have hle := pow2_mono (show 10 * k + 30 + 1 ≤ k - 3 + 2 ^ k / 8 by omega)
      have := Nat.pow_succ 2 (10 * k + 30)
      have := Nat.two_pow_pos (10 * k + 30)
      omega
    rw [he1, he2, hK8.2, ← Nat.pow_add]; rwa [hK8.2] at hpow
  have h3 : 20 * 2 ^ k ≤ (8 * 2 ^ k) ^ 10 := by
    have he1 : 8 * 2 ^ k = 2 ^ (k + 3) := by rw [Nat.pow_add]; omega
    have he2 : (2 ^ (k + 3)) ^ 10 = 2 ^ (10 * k + 30) := by
      rw [← Nat.pow_mul]; congr 1; omega
    have hle := pow2_mono (show k + 5 ≤ 10 * k + 30 by omega)
    have h32 : 2 ^ (k + 5) = 32 * 2 ^ k := by
      rw [Nat.pow_add, show (2 : Nat) ^ 5 = 32 from rfl, Nat.mul_comm]
    rw [he1, he2]; omega
  exact ⟨h1, h2, h3⟩

theorem init_reduction (k e : Nat) (hk : 10 ≤ k) (he : e ≤ 1) (y : Int)
    (hy1 : -(((8 * 2 ^ k) ^ 10 : Nat) : Int) ≤ y) (hy2 : y ≤ ((20 * 2 ^ k : Nat) : Int)) :
    -((2 ^ k / 2 : Nat) : Int) ≤ signedSeg (2 ^ k) e (2 ^ (2 ^ k / 2) - 2 ^ (2 ^ k / 8)) (2 ^ (2 ^ k / 8)) y ∧
    signedSeg (2 ^ k) e (2 ^ (2 ^ k / 2) - 2 ^ (2 ^ k / 8)) (2 ^ (2 ^ k / 8)) y < ((2 ^ k : Nat) : Int) := by
  let K := 2 ^ k
  let lo := 2 ^ (K / 2) - 2 ^ (K / 8)
  change -((K / 2 : Nat) : Int) ≤ signedSeg K e lo (2 ^ (K / 8)) y ∧ signedSeg K e lo (2 ^ (K / 8)) y < (K : Int)
  have ⟨hdig, hsteps, h20⟩ := init_params k hk
  have hKpos : 1 ≤ K := Nat.two_pow_pos k
  have hK2 : K = 2 * (K / 2) := by
    have := pow2_pred (show 1 ≤ k by omega); change 2 ^ k = _; omega
  have hK4 : K = 4 * (K / 4) := by
    have := pow2_pred (show 1 ≤ k by omega)
    have : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by rw [pow2_pred (show 1 ≤ k - 1 by omega), show k - 1 - 1 = k - 2 by omega]
    change 2 ^ k = _; omega
  have hK8 : K = 8 * (K / 8) := by
    have := pow2_pred (show 1 ≤ k by omega)
    have : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by rw [pow2_pred (show 1 ≤ k - 1 by omega), show k - 1 - 1 = k - 2 by omega]
    have : 2 ^ (k - 2) = 2 * 2 ^ (k - 3) := by rw [pow2_pred (show 1 ≤ k - 2 by omega), show k - 2 - 1 = k - 3 by omega]
    change 2 ^ k = _; omega
  have hU_le : 2 ^ (K / 8) ≤ 2 ^ (K / 2) := pow2_mono (by omega)
  have hB_pow : (8 * K) ^ 10 = 2 ^ (10 * (k + 3)) := by
    have : 8 * K = 2 ^ (k + 3) := by rw [Nat.pow_add]; omega
    rw [this, ← Nat.pow_mul]; congr 1; omega
  let bad : Int → Nat := fun z =>
    if z < -((K / 2 : Nat) : Int) then (-((K / 2 : Nat) : Int) - z).toNat
    else if (K : Int) ≤ z then (z - (K : Int) + 1).toNat
    else 0
  have step_bound : ∀ t z, lo < t → t ≤ 2 ^ (K / 2) →
      -(((8 * K) ^ 10 : Nat) : Int) ≤ z → z ≤ (((8 * K) ^ 10 : Nat) : Int) →
      -(((8 * K) ^ 10 : Nat) : Int) ≤ signedStep K e t z ∧
      signedStep K e t z ≤ (((8 * K) ^ 10 : Nat) : Int) ∧
      (bad (signedStep K e t z) = 0 ∨ bad (signedStep K e t z) + K / 8 ≤ bad z) := by
    intro t z ht1 ht2 hz1 hz2
    have hst_lo : 3 * (K / 8) ≤ s2 (t - 1) := by
      have hc := s2_compl (K / 2) (2 ^ (K / 2) - 1 - (t - 1)) (by omega)
      rw [show 2 ^ (K / 2) - 1 - (2 ^ (K / 2) - 1 - (t - 1)) = t - 1 by omega] at hc
      have := s2_le_of_lt_pow (K / 8) (2 ^ (K / 2) - 1 - (t - 1)) (by omega)
      omega
    have hst_hi : s2 (t - 1) ≤ K / 2 := s2_le_of_lt_pow (K / 2) (t - 1) (by omega)
    have hste_hi : s2 (t - 1 + e) ≤ K / 2 := by
      rcases Nat.lt_or_ge (t - 1 + e) (2 ^ (K / 2)) with h | h
      · exact s2_le_of_lt_pow (K / 2) _ h
      · rw [show t - 1 + e = 2 ^ (K / 2) by omega, s2_pow]; omega
    unfold signedStep
    have hs_lo_b := hz1
    have hs_hi_b := hz2
    by_cases hneg : z < 0
    · have hs : s2 (-1 - z).toNat ≤ 10 * (k + 3) := s2_le_of_lt_pow (10 * (k + 3)) _ (by rw [← hB_pow]; omega)
      rw [if_neg (by omega)]
      have hinc : (K / 4 : Int) ≤ (K : Int) - s2 (-1 - z).toNat - s2 (t - 1 + e) := by omega
      have hhi : z + K - s2 (-1 - z).toNat - s2 (t - 1 + e) < (K : Int) := by omega
      have hlo_b : -(((8 * K) ^ 10 : Nat) : Int) ≤ z + K - s2 (-1 - z).toNat - s2 (t - 1 + e) := by
        have := hinc; omega
      have hbad : bad (z + K - s2 (-1 - z).toNat - s2 (t - 1 + e)) = 0 ∨
          bad (z + K - s2 (-1 - z).toNat - s2 (t - 1 + e)) + K / 8 ≤ bad z := by
        let z' := z + K - s2 (-1 - z).toNat - s2 (t - 1 + e)
        show bad z' = 0 ∨ bad z' + K / 8 ≤ bad z
        by_cases h2 : z' < -((K / 2 : Nat) : Int)
        · right
          have h1 : z < -((K / 2 : Nat) : Int) := by omega
          simp only [bad, if_pos h1, if_pos h2]; omega
        · left
          simp only [bad, if_neg h2, if_neg (by omega : ¬ (K : Int) ≤ z')]
      have hK_le_B : K ≤ (8 * K) ^ 10 := by
        have : 20 * K ≤ (8 * K) ^ 10 := h20; omega
      exact ⟨hlo_b, by omega, hbad⟩
    · have hs : s2 z.toNat ≤ 10 * (k + 3) := by
        rcases Nat.lt_or_ge z.toNat ((8 * K) ^ 10) with h | h
        · exact s2_le_of_lt_pow (10 * (k + 3)) _ (by rw [← hB_pow]; omega)
        · have : z.toNat = 2 ^ (10 * (k + 3)) := by rw [← hB_pow]; omega
          rw [this, s2_pow]; omega
      rw [if_pos (by omega)]
      have hdec : (K / 8 : Int) ≤ (s2 (t - 1) : Int) - (s2 z.toNat : Int) := by omega
      have hlo_b : -(((8 * K) ^ 10 : Nat) : Int) ≤ z + s2 z.toNat - s2 (t - 1) := by
        have hK_le_B : K / 2 ≤ (8 * K) ^ 10 := by
          have : 20 * K ≤ (8 * K) ^ 10 := h20; omega
        omega
      have hhi_b : z + s2 z.toNat - s2 (t - 1) ≤ (((8 * K) ^ 10 : Nat) : Int) := by omega
      have hbad : bad (z + s2 z.toNat - s2 (t - 1)) = 0 ∨
          bad (z + s2 z.toNat - s2 (t - 1)) + K / 8 ≤ bad z := by
        let z' := z + s2 z.toNat - s2 (t - 1)
        show bad z' = 0 ∨ bad z' + K / 8 ≤ bad z
        by_cases h4 : (K : Int) ≤ z'
        · right
          have h2 : (K : Int) ≤ z := by omega
          simp only [bad, if_neg (by omega : ¬ z < -((K / 2 : Nat) : Int)), if_pos h2,
            if_neg (by omega : ¬ z' < -((K / 2 : Nat) : Int)), if_pos h4]; omega
        · left
          simp only [bad, if_neg (by omega : ¬ z' < -((K / 2 : Nat) : Int)), if_neg h4]
      exact ⟨hlo_b, hhi_b, hbad⟩
  have run_bad : ∀ m z, m ≤ 2 ^ (K / 8) →
      -(((8 * K) ^ 10 : Nat) : Int) ≤ z → z ≤ (((8 * K) ^ 10 : Nat) : Int) →
      -(((8 * K) ^ 10 : Nat) : Int) ≤ signedSeg K e lo m z ∧
      signedSeg K e lo m z ≤ (((8 * K) ^ 10 : Nat) : Int) ∧
      (bad (signedSeg K e lo m z) = 0 ∨ bad (signedSeg K e lo m z) + m * (K / 8) ≤ bad z) := by
    intro m; induction m with
    | zero => intro z _ h1 h2; exact ⟨h1, h2, Or.inr (by simp [signedSeg])⟩
    | succ m ih =>
      intro z hm h1 h2
      simp only [signedSeg]
      have ⟨a1, a2, ab⟩ := step_bound (lo + m + 1) z (by omega) (by omega) h1 h2
      obtain ⟨b1, b2, bb⟩ := ih (signedStep K e (lo + m + 1) z) (by omega) a1 a2
      refine ⟨b1, b2, ?_⟩
      rcases bb with hz0 | hbd
      · exact Or.inl hz0
      · rcases ab with hz0' | hab
        · rw [hz0'] at hbd
          have hzero : ∀ k w, k ≤ 2 ^ (K / 8) → bad w = 0 →
              -(((8 * K) ^ 10 : Nat) : Int) ≤ w → w ≤ (((8 * K) ^ 10 : Nat) : Int) →
              bad (signedSeg K e lo k w) = 0 := by
            intro k; induction k with
            | zero => intro w _ hw _ _; exact hw
            | succ k ihk =>
              intro w hk hw hw1 hw2
              simp only [signedSeg]
              have ⟨c1, c2, cb⟩ := step_bound (lo + k + 1) w (by omega) (by omega) hw1 hw2
              have h0' : bad (signedStep K e (lo + k + 1) w) = 0 := by
                rcases cb with h | h
                · exact h
                · rw [hw] at h; omega
              exact ihk _ (by omega) h0' c1 c2
          exact Or.inl (hzero m _ (by omega) hz0' a1 a2)
        · right
          have hmul : (m + 1) * (K / 8) = m * (K / 8) + K / 8 := Nat.succ_mul m (K / 8)
          omega
  have hy2' : y ≤ (((8 * K) ^ 10 : Nat) : Int) := by
    have : 20 * K ≤ (8 * K) ^ 10 := h20
    change y ≤ ((20 * K : Nat) : Int) at hy2; omega
  obtain ⟨_, _, hres⟩ := run_bad (2 ^ (K / 8)) y (Nat.le_refl _) hy1 hy2'
  have hbad0 : bad (signedSeg K e lo (2 ^ (K / 8)) y) = 0 := by
    rcases hres with h0 | hle
    · exact h0
    · have hby : bad y ≤ (8 * K) ^ 10 := by
        have hK_le_B : K / 2 ≤ (8 * K) ^ 10 := by have : 20 * K ≤ (8 * K) ^ 10 := h20; omega
        have hy1' : -(((8 * K) ^ 10 : Nat) : Int) ≤ y := hy1
        simp only [bad]
        by_cases h1 : y < -((K / 2 : Nat) : Int)
        · rw [if_pos h1]; omega
        · rw [if_neg h1]
          by_cases h2 : (K : Int) ≤ y
          · rw [if_pos h2]; omega
          · rw [if_neg h2]; omega
      have hmul : 2 ^ (K / 8) * (K / 8) = (K / 8) * 2 ^ (K / 8) := Nat.mul_comm _ _
      have hlt : (8 * K) ^ 10 < (K / 8) * 2 ^ (K / 8) := hsteps
      have h1 : (K / 8) * 2 ^ (K / 8) ≤ bad y := by
        rw [hmul] at hle; exact Nat.le_trans (Nat.le_add_left _ _) hle
      exact absurd (Nat.lt_of_lt_of_le hlt (Nat.le_trans h1 hby)) (Nat.lt_irrefl _)
  simp only [bad] at hbad0
  split at hbad0
  · omega
  · split at hbad0 <;> omega

theorem signedSeg_lower_half (k e : Nat) (hk : 10 ≤ k) (he : e ≤ 1) :
    let K := 2 ^ k
    ∀ n lo y, lo + n ≤ 2 ^ (K / 2) → -((K / 2 : Nat) : Int) ≤ y →
      -((K / 2 : Nat) : Int) ≤ signedSeg K e lo n y := by
  intro K n; induction n with
  | zero => intro _ y _ hy; exact hy
  | succ n ih =>
    intro lo y hn hy
    rw [signedSeg_step_last]
    have hK2 : K = 2 * (K / 2) := by
      have := pow2_pred (show 1 ≤ k by omega); change 2 ^ k = _; omega
    have hst : s2 lo ≤ K / 2 := s2_le_of_lt_pow (K / 2) lo (by omega)
    have hk_le : k ≤ K / 2 := by
      have h1 := lt_two_pow' (k - 1)
      have : K / 2 = 2 ^ (k - 1) := by have := pow2_pred (show 1 ≤ k by omega); change 2 ^ k / 2 = _; omega
      omega
    have hste : s2 (lo + e) ≤ K / 2 := by
      rcases Nat.lt_or_ge (lo + e) (2 ^ (K / 2)) with h | h
      · exact s2_le_of_lt_pow (K / 2) _ h
      · rw [show lo + e = 2 ^ (K / 2) by omega, s2_pow]; omega
    have hprev := ih (lo + 1) y (by omega) hy
    unfold signedStep; rw [Nat.add_sub_cancel]
    generalize signedSeg K e (lo + 1) n y = z at hprev ⊢
    by_cases hneg : z < 0
    · have hlt_z : (-1 - z).toNat < 2 ^ k := by change (-1 - z).toNat < K; omega
      have := s2_le_of_lt_pow k (-1 - z).toNat hlt_z
      have hK2' : (2 ^ k : Nat) = 2 * (K / 2) := hK2
      rw [if_neg (by omega : ¬ 0 ≤ z)]; omega
    · rw [if_pos (by omega : 0 ≤ z)]; omega

/-! ## Finite check `base` (runs in native C via precompiled `BaseLib`) -/

private theorem base_ok : baseOk = true := by
  native_decide

private theorem base_h15 : 32768 ≤ 2 ^ 128 := by
  have := pow2_mono (show 15 ≤ 128 by omega)
  have : (2 : Nat) ^ 15 = 32768 := by decide
  omega

private theorem base_h128 : 2 ^ 128 + 2 ^ 128 ≤ 2 ^ 512 := by
  have := pow2_mono (show 129 ≤ 512 by omega)
  have : 2 ^ 129 = 2 * 2 ^ 128 := by rw [Nat.pow_succ, Nat.mul_comm]
  omega

private theorem base_up (lo0 : Nat) (hlo_le : lo0 ≤ 2 ^ 512) (h32 : 32768 ≤ lo0)
    (y0 : Int) (hinit_hi : y0 < 1024) :
    signedSeg 1024 0 32768 (lo0 - 32768) y0 ≤ 1844 := by
  let Y : Nat → Nat := fun j => max 1025 (signedSeg 1024 0 (lo0 - j) j y0).toNat
  have hY := rev_dec_bound rev_1025_1 512 lo0 hlo_le Y
    (by simp only [Y, signedSeg]; omega)
    (fun j hj => by
      have hj_lt : lo0 - j - 1 < 2 ^ 512 := by omega
      have hs := signedSeg_step_last 1024 0 (lo0 - (j + 1)) j y0
      rw [show lo0 - (j + 1) + 1 = lo0 - j by omega] at hs
      simp only [Y]; rw [hs]; unfold signedStep cmpStep
      have hst := s2_le_of_lt_pow 512 (lo0 - j - 1) hj_lt
      rw [show lo0 - 1 - j = lo0 - j - 1 by omega]
      by_cases hneg : signedSeg 1024 0 (lo0 - j) j y0 < 0
      · rw [if_neg (by omega)]; simp only [Nat.add_zero]; omega
      · rw [if_pos (by omega)]
        have hG := step_le_G (show (signedSeg 1024 0 (lo0 - j) j y0).toNat ≤ max 1025 (signedSeg 1024 0 (lo0 - j) j y0).toNat by omega)
        unfold step at hG; omega)
    (lo0 - 32768) (Nat.sub_le _ _)
  simp only [Y, show lo0 - (lo0 - 32768) = 32768 by omega] at hY
  omega

private theorem base_mid (y : Int)
    (hy1 : -(((8 * 1024) ^ 10 : Nat) : Int) ≤ y) (hy2 : y ≤ ((20 * 1024 : Nat) : Int)) :
    -4096 ≤ signedSeg 1024 0 32768 (2 ^ 512 - 32768) y ∧
    signedSeg 1024 0 32768 (2 ^ 512 - 32768) y < 8193 := by
  have h1024 : (1024 : Nat) = 2 ^ 10 := rfl
  have h15 := base_h15
  have h128 := base_h128
  let lo0 := 2 ^ 512 - 2 ^ 128
  have hsplit : 2 ^ 512 - 32768 = (lo0 - 32768) + 2 ^ 128 := by
    have : lo0 = 2 ^ 512 - 2 ^ 128 := rfl
    generalize 2 ^ 512 = U, 2 ^ 128 = V at h15 h128 this ⊢; omega
  have hadd_lo : 32768 + (lo0 - 32768) = lo0 := by
    have : lo0 = 2 ^ 512 - 2 ^ 128 := rfl
    generalize 2 ^ 512 = U, 2 ^ 128 = V at h15 h128 this ⊢; omega
  rw [hsplit, signedSeg_split, hadd_lo]
  have hinit := init_reduction 10 0 (Nat.le_refl _) (by decide) y (by simpa [h1024] using hy1) (by simpa [h1024] using hy2)
  have hinit' : -512 ≤ signedSeg 1024 0 lo0 (2 ^ 128) y ∧ signedSeg 1024 0 lo0 (2 ^ 128) y < 1024 := by
    rw [← h1024] at hinit
    change -((1024 / 2 : Nat) : Int) ≤ signedSeg 1024 0 (2 ^ (1024 / 2) - 2 ^ (1024 / 8)) (2 ^ (1024 / 8)) y ∧
      signedSeg 1024 0 (2 ^ (1024 / 2) - 2 ^ (1024 / 8)) (2 ^ (1024 / 8)) y < 1024 at hinit
    rw [show 1024 / 2 = 512 by decide, show 1024 / 8 = 128 by decide] at hinit
    exact hinit
  have hlo_le : lo0 ≤ 2 ^ 512 := Nat.sub_le _ _
  have h32 : 32768 ≤ lo0 := by
    have : lo0 = 2 ^ 512 - 2 ^ 128 := rfl
    generalize 2 ^ 512 = U, 2 ^ 128 = V at h15 h128 this ⊢; omega
  have hlow : -512 ≤ signedSeg 1024 0 32768 (lo0 - 32768) (signedSeg 1024 0 lo0 (2 ^ 128) y) :=
    signedSeg_lower_half 10 0 (Nat.le_refl _) (by decide) (lo0 - 32768) 32768
      (signedSeg 1024 0 lo0 (2 ^ 128) y)
      (by change _ ≤ 2 ^ 512; omega) hinit'.1
  have hup := base_up lo0 hlo_le h32 (signedSeg 1024 0 lo0 (2 ^ 128) y) hinit'.2
  exact ⟨by omega, by omega⟩

/-- **Proposition 7, base case `P₀(1024)`.** -/
theorem descent_base : Pe 0 1024 := by
  have h15 := base_h15
  have h128 := base_h128
  have hbase_eq : baseLoop 32768 10014 (Array.replicate baseW 0) (List.range baseW) = true := base_ok
  have hmerge : ∀ y₁ y₂ : Int,
      -(((8 * 1024) ^ 10 : Nat) : Int) ≤ y₁ → y₁ ≤ ((20 * 1024 : Nat) : Int) →
      -(((8 * 1024) ^ 10 : Nat) : Int) ≤ y₂ → y₂ ≤ ((20 * 1024 : Nat) : Int) →
      signedSeg 1024 0 22754 (2 ^ 512 - 22754) y₁ = signedSeg 1024 0 22754 (2 ^ 512 - 22754) y₂ := by
    intro y₁ y₂ a1 a2 b1 b2
    have hsp : 2 ^ 512 - 22754 = 10014 + (2 ^ 512 - 32768) := by
      generalize 2 ^ 512 = U, 2 ^ 128 = V at h15 h128 ⊢; omega
    rw [hsp, signedSeg_split, signedSeg_split, show 22754 + 10014 = 32768 by decide]
    obtain ⟨l1, u1⟩ := base_mid y₁ a1 a2
    obtain ⟨l2, u2⟩ := base_mid y₂ b1 b2
    have hb1 := baseLoop_sound 10014 32768 (Array.replicate baseW 0) (List.range baseW) hbase_eq (by decide) (by decide)
      (Array.size_replicate ..) (fun u hu => Or.inl (by simp [Array.getElem_replicate]))
      (signedSeg 1024 0 32768 (2 ^ 512 - 32768) y₁) (List.mem_range.mpr (by unfold baseW; omega)) l1 u1
    have hb2 := baseLoop_sound 10014 32768 (Array.replicate baseW 0) (List.range baseW) hbase_eq (by decide) (by decide)
      (Array.size_replicate ..) (fun u hu => Or.inl (by simp [Array.getElem_replicate]))
      (signedSeg 1024 0 32768 (2 ^ 512 - 32768) y₂) (List.mem_range.mpr (by unfold baseW; omega)) l2 u2
    rw [hb1, hb2]
  intro y₁ y₂ a1 a2 b1 b2
  rw [signedRun_eq_seg, signedRun_eq_seg,
      show 2 ^ (1024 / 2) = 22754 + (2 ^ 512 - 22754) by
        rw [show 1024 / 2 = 512 by decide]
        generalize 2 ^ 512 = U, 2 ^ 128 = V at h15 h128 ⊢; omega,
      signedSeg_split, signedSeg_split, Nat.zero_add, hmerge y₁ y₂ a1 a2 b1 b2]

end Cand
end DR

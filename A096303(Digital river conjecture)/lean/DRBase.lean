/-
  A096303, round 3: the base `P₀(4096)` of the new tower (`K₀ = 4096`).

  * `base_traj` (§9 at `k = 12`): after the initial reduction the state stays `≥ −K/2`, and its
    excess over `K` is dominated on clocks `≥ 2^11` by `R₀(17) ≤ 24` (`rev_top`,
    `G(24) + 1 ≤ 17 + 11`), so `y ≤ K + 24` on `[2048, 3K]`.
  * `hand_final` (§§10–11, `DRBaseHand`): on `t ≤ 3K` every such trajectory is 4097 at `t = 2161`.
-/
import DRBaseHand

namespace DR
namespace Cand

/-- **Round 3, §9 at the base scale.** The trajectory of a start in the range of `P₀(4096)` on
    the clocks `t ≤ 3K`. -/
theorem base_traj (k : Nat) (hk : k = 12) (y : Int)
    (hy1 : -(((8 * 2 ^ k) ^ 10 : Nat) : Int) ≤ y) (hy2 : y ≤ ((20 * 2 ^ k : Nat) : Int)) :
    ∃ st : Nat → Int, signedRun (2 ^ k) 0 (2 ^ (2 ^ k / 2)) y = signedSeg (2 ^ k) 0 0 2161 (st 2161) ∧
      (∀ t, t < 12288 → st t = signedStep (2 ^ k) 0 (t + 1) (st (t + 1))) ∧
      (∀ t, t ≤ 12288 → -2048 ≤ st t) ∧ (∀ t, 2048 ≤ t → t ≤ 12288 → st t ≤ 4120) := by
  have hk1 : 12 ≤ k := by omega
  have hk2 : k ≤ 16 := by omega
  generalize hK : 2 ^ k = K
  have hK4 : K = 4096 := by rw [← hK, hk]
  have hK12 : 4096 ≤ K := by rw [← hK]; have := pow2_mono hk1; simpa using this
  have hK8 : K = 8 * (K / 8) := by
    rw [← hK, show k = (k - 3) + 3 by omega, Nat.pow_add]; simp; omega
  have hU0 := Nat.two_pow_pos (K / 2)
  have hE0 := Nat.two_pow_pos (K / 8)
  let lo0 := 2 ^ (K / 2) - 2 ^ (K / 8)
  let st : Nat → Int := fun t => signedSeg K 0 t (2 ^ (K / 2) - t) y
  have h2K_le : 3 * K + 1 ≤ lo0 := by
    have h1 : 2 ^ (K / 8) + 2 ^ (K / 8) ≤ 2 ^ (K / 2) := by
      have := pow2_mono (show K / 8 + 1 ≤ K / 2 by omega)
      rw [Nat.pow_succ] at this; omega
    have h2 : 3 * K + 1 ≤ 2 ^ (K / 8) := by
      have h3 : 4 * K ≤ 2 ^ (k + 2) := by rw [Nat.pow_add, hK]; omega
      have h5 : 2 ^ (k + 2) ≤ 2 ^ (K / 8) := by
        apply pow2_mono
        have := lin_le_pow_from 8 24 10 (by decide) (by decide) k (by omega)
        omega
      omega
    omega
  have hst_eq : ∀ t, t ≤ lo0 → st t = signedSeg K 0 t (lo0 - t) (st lo0) := by
    intro t ht
    show signedSeg K 0 t (2 ^ (K / 2) - t) y =
      signedSeg K 0 t (lo0 - t) (signedSeg K 0 lo0 (2 ^ (K / 2) - lo0) y)
    have hsp : 2 ^ (K / 2) - t = (lo0 - t) + (2 ^ (K / 2) - lo0) := by omega
    rw [hsp, signedSeg_split, show t + (lo0 - t) = lo0 by omega]
  have hst_step : ∀ t, t < lo0 → st t = signedStep K 0 (t + 1) (st (t + 1)) := by
    intro t ht
    rw [hst_eq t (by omega), hst_eq (t + 1) (by omega),
      show lo0 - t = (lo0 - (t + 1)) + 1 by omega, signedSeg_step_last]
  have hinit : -((K / 2 : Nat) : Int) ≤ st lo0 ∧ st lo0 < (K : Int) := by
    have hU : 2 ^ (K / 2) - lo0 = 2 ^ (K / 8) := by
      have := pow2_mono (show K / 8 ≤ K / 2 by omega); omega
    show -((K / 2 : Nat) : Int) ≤ signedSeg K 0 lo0 (2 ^ (K / 2) - lo0) y ∧
      signedSeg K 0 lo0 (2 ^ (K / 2) - lo0) y < (K : Int)
    rw [hU]
    have := init_reduction k 0 (by omega) (by decide) y hy1 hy2
    rw [hK] at this
    exact this
  have hlo_half : ∀ t, t ≤ lo0 → -((K / 2 : Nat) : Int) ≤ st t := by
    intro t ht; rw [hst_eq t ht]
    have h := signedSeg_lower_half k 0 (by omega) (by decide)
    dsimp only at h
    rw [hK] at h
    exact h (lo0 - t) t (st lo0) (by omega) hinit.1
  -- the excess over `K` on clocks `≥ 2^11` (§9 with `R₀(17) ≤ 24`)
  have hG24 : G 24 + 1 ≤ 17 + 11 := by rw [G_val 24 27 (by decide +kernel)]; decide
  have hkK : 2 ^ 11 ≤ 2048 := by decide
  let Y : Nat → Nat := fun j => max 17 (st (lo0 - j) - (K : Int)).toNat
  have hY := rev_top 11 rev_0_17 hG24 lo0 2048 hkK Y
    (by simp only [Y, Nat.sub_zero]; omega)
    (fun j hj hMj => by
      have hs := hst_step (lo0 - j - 1) (by omega)
      rw [show lo0 - j - 1 + 1 = lo0 - j by omega] at hs
      have hlo_p := hlo_half (lo0 - j) (by omega)
      simp only [Y] at hMj ⊢
      rw [show lo0 - (j + 1) = lo0 - j - 1 by omega, hs]
      unfold signedStep revStep
      rw [show lo0 - 1 - j = lo0 - j - 1 by omega, Nat.add_zero]
      by_cases hneg : st (lo0 - j) < 0
      · rw [if_neg (by omega)]; omega
      · rw [if_pos (by omega)]
        by_cases hKx : st (lo0 - j) < (K : Int)
        · have := s2_le_of_lt_pow k (st (lo0 - j)).toNat (by omega); omega
        · have hx_lt : (st (lo0 - j) - (K : Int)).toNat < K := by
            have := hinit.2
            omega
          have hse : s2 (st (lo0 - j)).toNat = 1 + s2 (st (lo0 - j) - (K : Int)).toNat := by
            rw [show (st (lo0 - j)).toNat = 2 ^ k + (st (lo0 - j) - (K : Int)).toNat by omega]
            exact s2_add_pow k _ (by omega)
          have hG : (st (lo0 - j) - (K : Int)).toNat + s2 (st (lo0 - j) - (K : Int)).toNat ≤
              G (st (lo0 - j) - (K : Int)).toNat := by
            have := step_le_G (Nat.le_refl (st (lo0 - j) - (K : Int)).toNat)
            unfold step at this; exact this
          have hGm : G (st (lo0 - j) - (K : Int)).toNat ≤
              G (max 17 (st (lo0 - j) - (K : Int)).toNat) := G_mono (by omega)
          rw [hse]; omega)
  refine ⟨st, ?_, fun t ht => hst_step t (by omega), fun t ht => ?_, fun t h1 h2 => ?_⟩
  · show signedRun K 0 (2 ^ (K / 2)) y = signedSeg K 0 0 2161 (signedSeg K 0 2161 (2 ^ (K / 2) - 2161) y)
    rw [signedRun_eq_seg, show 2 ^ (K / 2) = 2161 + (2 ^ (K / 2) - 2161) by omega, signedSeg_split,
      Nat.zero_add, show 2161 + (2 ^ (K / 2) - 2161) - 2161 = 2 ^ (K / 2) - 2161 by omega]
  · have := hlo_half t (by omega); omega
  · have := hY (lo0 - t) (by omega)
    simp only [Y, show lo0 - (lo0 - t) = t by omega] at this
    omega

/-- Round 3 §§10–11 on the clocks `t ≤ 3K`: every trajectory is 4097 at `t = 2161`. -/
theorem hand_final (st : Nat → Int)
    (hs : ∀ t, t < 12288 → st t = signedStep 4096 0 (t + 1) (st (t + 1)))
    (hlo : ∀ t, t ≤ 12288 → -2048 ≤ st t) (hhi : ∀ t, 2048 ≤ t → t ≤ 12288 → st t ≤ 4120) :
    st 2161 = 4097 := by
  have hstep : ∀ T, T ≤ 12288 → ∀ n, n < 4096 → n < T →
      st (T - (n + 1)) = signedStep 4096 0 (T - n) (st (T - n)) := by
    intro T hT n _ hnT
    rw [show T - (n + 1) = T - n - 1 by omega, hs _ (by omega), show T - n - 1 + 1 = T - n by omega]
  have s21 : s2 2 = 1 := s2_val 2 1 (by decide +kernel)
  have s11 : s2 1 = 1 := s2_val 1 1 (by decide +kernel)
  have A1 : IntA (fun n => st (12288 - n)) 12288 := by
    refine ⟨fun n hn => ?_, fun n hn => hstep 12288 (Nat.le_refl _) n hn (by omega),
      fun n hn => hlo _ (by omega), fun n hn => hhi _ (by omega) (by omega)⟩
    have := time_digit 2 12 n s21 (by rw [pow12]; omega)
    rw [pow12, show 2 * 4096 + (4096 - 1 - n) = 12288 - n - 1 by omega] at this; exact this
  have A2 : IntA (fun n => st (8192 - n)) 8192 := by
    refine ⟨fun n hn => ?_, fun n hn => hstep 8192 (by decide) n hn (by omega),
      fun n hn => hlo _ (by omega), fun n hn => hhi _ (by omega) (by omega)⟩
    have := time_digit 1 12 n s11 (by rw [pow12]; omega)
    rw [pow12, show 1 * 4096 + (4096 - 1 - n) = 8192 - n - 1 by omega] at this; exact this
  have B : IntB (fun n => st (4096 - n)) 4096 := by
    refine ⟨fun n hn => ?_, fun n hn => hstep 4096 (by decide) n hn (by omega),
      fun n hn => hhi _ (by omega) (by omega)⟩
    have := s2_compl 12 n (by rw [pow12]; omega)
    rw [pow12, show 4096 - 1 - n = 4096 - n - 1 by omega] at this; exact this
  have h1 := A1.first
  have h2 := A2.second h1
  exact B.final h2

/-- The base with `K` kept symbolic (the exponent `K/2 = 2048` is never evaluated). -/
theorem base_pe (K : Nat) (hK : K = 2 ^ 12) : Pe 0 K := by
  have hall : ∀ y : Int, -(((8 * K) ^ 10 : Nat) : Int) ≤ y → y ≤ ((20 * K : Nat) : Int) →
      signedRun K 0 (2 ^ (K / 2)) y = signedSeg K 0 0 2161 4097 := by
    intro y hy1 hy2
    rw [hK] at hy1 hy2 ⊢
    obtain ⟨st, e, hs, hl, hh⟩ := base_traj 12 rfl y hy1 hy2
    rw [e, hand_final st (fun t ht => by have := hs t ht; rwa [pow12] at this) hl hh]
  intro y₁ y₂ h1 h2 h3 h4
  rw [hall y₁ h1 h2, hall y₂ h3 h4]

/-- **The base `P₀(4096)`** (round 3, §§9–11). -/
theorem base_4096 : Pe 0 4096 := base_pe 4096 (by decide)

end Cand
end DR

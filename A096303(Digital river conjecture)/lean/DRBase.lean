/-
  A096303, round 3: the base `P₀(4096)` of the new tower (`K₀ = 4096`).

  * `base_window` (§9 at `k = 12`): after the initial reduction the state stays `≥ −K/2`, and its
    excess over `K` is dominated on clocks `≥ 2K` (top bit `≥ k`) by `R₀(17) ≤ 24`
    (`rev_top`, `G(24) + 1 ≤ 17 + 12`). So at `t = 2K` the state lies in `[−2048, 4120]`.
  * `prop_final` (`DRBaseChain`): from `t = 2K` every such state ends at 4130 (kernel propagation;
    this replaces the hand argument of §§10–11).
-/
import DRBaseChain
import DRDescent

namespace DR
namespace Cand

/-- **Round 3, §9 at the base scale.** For `12 ≤ k ≤ 16` and a start in the range of `P₀`,
    the state at `t = 2K` lies in `[−K/2, K + 24]`. -/
theorem base_window (k : Nat) (hk1 : 12 ≤ k) (hk2 : k ≤ 16) (y : Int)
    (hy1 : -(((8 * 2 ^ k) ^ 10 : Nat) : Int) ≤ y) (hy2 : y ≤ ((20 * 2 ^ k : Nat) : Int)) :
    -((2 ^ k / 2 : Nat) : Int) ≤ signedSeg (2 ^ k) 0 (2 * 2 ^ k) (2 ^ (2 ^ k / 2) - 2 * 2 ^ k) y ∧
    signedSeg (2 ^ k) 0 (2 * 2 ^ k) (2 ^ (2 ^ k / 2) - 2 * 2 ^ k) y ≤ ((2 ^ k : Nat) : Int) + 24 := by
  generalize hK : 2 ^ k = K
  have hK12 : 4096 ≤ K := by rw [← hK]; have := pow2_mono hk1; simpa using this
  have hK8 : K = 8 * (K / 8) := by
    rw [← hK, show k = (k - 3) + 3 by omega, Nat.pow_add]; simp; omega
  have hU0 := Nat.two_pow_pos (K / 2)
  have hE0 := Nat.two_pow_pos (K / 8)
  let lo0 := 2 ^ (K / 2) - 2 ^ (K / 8)
  let st : Nat → Int := fun t => signedSeg K 0 t (2 ^ (K / 2) - t) y
  have h2K_le : 2 * K + 1 ≤ lo0 := by
    have h1 : 2 ^ (K / 8) + 2 ^ (K / 8) ≤ 2 ^ (K / 2) := by
      have := pow2_mono (show K / 8 + 1 ≤ K / 2 by omega)
      rw [Nat.pow_succ] at this; omega
    have h2 : 2 * K + 1 ≤ 2 ^ (K / 8) := by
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
  -- the excess over `K` on clocks `≥ 2K`
  have hG24 : G 24 + 1 ≤ 17 + k := by rw [G_val 24 27 (by decide +kernel)]; omega
  have hkK : 2 ^ k ≤ 2 * K := by omega
  let Y : Nat → Nat := fun j => max 17 (st (lo0 - j) - (K : Int)).toNat
  have hY := rev_top k rev_0_17 hG24 lo0 (2 * K) hkK Y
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
  have h2K := hY (lo0 - 2 * K) (by omega)
  simp only [Y, show lo0 - (lo0 - 2 * K) = 2 * K by omega] at h2K
  have hlo := hlo_half (2 * K) (by omega)
  exact ⟨hlo, by show st (2 * K) ≤ _; omega⟩

/-- The base with `K` kept symbolic (the exponent `K/2 = 2048` is never evaluated). -/
theorem base_pe (K : Nat) (hK : K = 2 ^ 12) : Pe 0 K := by
  have hall : ∀ y : Int, -(((8 * K) ^ 10 : Nat) : Int) ≤ y → y ≤ ((20 * K : Nat) : Int) →
      signedRun K 0 (2 ^ (K / 2)) y = 4130 := by
    intro y hy1 hy2
    rw [hK] at hy1 hy2
    have hw := base_window 12 (Nat.le_refl _) (by decide) y hy1 hy2
    rw [← hK] at hw
    have hK13 : 2 * K = 2 ^ 13 := by rw [hK]
    have hU : 2 * K ≤ 2 ^ (K / 2) := by
      rw [hK13]; exact pow2_mono (by rw [hK]; decide)
    rw [signedRun_eq_seg, show 2 ^ (K / 2) = 2 * K + (2 ^ (K / 2) - 2 * K) by omega,
      signedSeg_split, Nat.zero_add, ← signedRun_eq_seg]
    have hK4 : K = 4096 := by rw [hK]
    generalize signedSeg K 0 (2 * K) (2 ^ (K / 2) - 2 * K) y = z at hw ⊢
    subst hK4
    exact prop_final z (by have := hw.1; omega) (by have := hw.2; omega)
  intro y₁ y₂ h1 h2 h3 h4
  rw [hall y₁ h1 h2, hall y₂ h3 h4]

/-- **The base `P₀(4096)`** (round 3, base scale): every start ends at 4130. -/
theorem base_4096 : Pe 0 4096 := base_pe 4096 (by decide)

end Cand
end DR

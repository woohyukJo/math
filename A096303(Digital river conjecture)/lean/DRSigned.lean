/-
  A096303 proof candidate: notation (the tower `K_r`), the signed recurrence and `P_e(K)`
  (Section 4), the exact descent and the local identities of Proposition 7, and Lemma 6.
-/
import DRMid

namespace DR
namespace Cand

/-! ## Notation of the candidate -/

/-- The tower `K₀ = 1024`, `K_{r+1} = 2^(K_r + 1)`. -/
def Ktow : Nat → Nat
  | 0 => 4096
  | r + 1 => 2 ^ (Ktow r + 1)

theorem Ktow_succ (r : Nat) : Ktow (r + 1) = 2 ^ (Ktow r + 1) := rfl

/-- `r ≤ K_r`: the tower is unbounded. -/
theorem le_Ktow (r : Nat) : r ≤ Ktow r := by
  induction r with
  | zero => exact Nat.zero_le _
  | succ r ih =>
    rw [Ktow_succ]
    have := lt_two_pow' (Ktow r + 1)
    omega

/-- `K_r ≥ 1024`. -/
theorem Ktow_ge (r : Nat) : 1024 ≤ Ktow r := by
  induction r with
  | zero => decide
  | succ r ih => rw [Ktow_succ]; have := lt_two_pow' (Ktow r + 1); omega

/-- Every `K_r` is a power of two `2^d` with `d ≥ 10`. -/
theorem Ktow_pow (r : Nat) : ∃ d, 10 ≤ d ∧ Ktow r = 2 ^ d := by
  cases r with
  | zero => exact ⟨12, by decide, rfl⟩
  | succ r => exact ⟨Ktow r + 1, by have := Ktow_ge r; omega, rfl⟩

/-! ## The signed recurrence and `P_e(K)` (Section 4) -/

/-- One update of eq. `signed` at time `t ≥ 1`:
    `y' = F(y) − s(t−1)` for `y ≥ 0`, and `y' = y + K − s(−1−y) − s(t−1+e)` for `y < 0`. -/
def signedStep (K e t : Nat) (y : Int) : Int :=
  if 0 ≤ y then y + (s2 y.toNat : Int) - (s2 (t - 1) : Int)
  else y + (K : Int) - (s2 (-1 - y).toNat : Int) - (s2 (t - 1 + e) : Int)

/-- Apply the updates for `t = n, n−1, …, 1`, in that order. -/
def signedRun (K e : Nat) : Nat → Int → Int
  | 0, y => y
  | n + 1, y => signedRun K e n (signedStep K e (n + 1) y)

/-- `P_e(K)`: every start `−(8K)^10 ≤ y ≤ 20K` ends, after the updates
    `t = U, …, 1` with `U = 2^(K/2)`, at the same value. -/
def Pe (e K : Nat) : Prop :=
  ∀ y₁ y₂ : Int,
    -(((8 * K) ^ 10 : Nat) : Int) ≤ y₁ → y₁ ≤ ((20 * K : Nat) : Int) →
    -(((8 * K) ^ 10 : Nat) : Int) ≤ y₂ → y₂ ≤ ((20 * K : Nat) : Int) →
    signedRun K e (2 ^ (K / 2)) y₁ = signedRun K e (2 ^ (K / 2)) y₂

/-- Apply the updates `t = lo + n, …, lo + 1`, in that order. -/
def signedSeg (K e lo : Nat) : Nat → Int → Int
  | 0, y => y
  | n + 1, y => signedSeg K e lo n (signedStep K e (lo + n + 1) y)

theorem signedRun_eq_seg (K e : Nat) : ∀ n y, signedRun K e n y = signedSeg K e 0 n y := by
  intro n
  induction n with
  | zero => intro y; rfl
  | succ n ih =>
    intro y
    simp only [signedRun, signedSeg, Nat.zero_add]
    exact ih _

theorem signedSeg_split (K e lo m : Nat) : ∀ n y,
    signedSeg K e lo (m + n) y = signedSeg K e lo m (signedSeg K e (lo + m) n y) := by
  intro n
  induction n with
  | zero => intro y; rfl
  | succ n ih =>
    intro y
    rw [← Nat.add_assoc]
    simp only [signedSeg]
    rw [ih, show lo + (m + n) + 1 = lo + m + n + 1 by omega]

/-! ## Proposition 7 (descent) -/

/-! ### Exact descent: conjugation of `P_{K}` near `K` to `P_D` (proved) -/

theorem descent_identity (D u e : Nat) (z : Int) (hu1 : 1 ≤ u) (hu : u ≤ 2 ^ D)
    (hz1 : -((2 ^ (D + 1) : Nat) : Int) ≤ z) (hz2 : z < ((2 ^ (D + 1) : Nat) : Int)) :
    signedStep (2 ^ (D + 1)) e (2 ^ D + u) (((2 ^ (D + 1) : Nat) : Int) + z) =
      ((2 ^ (D + 1) : Nat) : Int) + signedStep D 0 u z := by
  have ht : s2 (2 ^ D + u - 1) = 1 + s2 (u - 1) := by
    rw [show 2 ^ D + u - 1 = 2 ^ D + (u - 1) by omega]
    exact s2_add_pow D (u - 1) (by omega)
  unfold signedStep
  by_cases hz : 0 ≤ z
  · have hy : (((2 ^ (D + 1) : Nat) : Int) + z).toNat = 2 ^ (D + 1) + z.toNat := by omega
    have hs := s2_add_pow (D + 1) z.toNat (by omega)
    rw [if_pos (by omega), if_pos hz, hy, hs, ht]
    omega
  · have hw : (-1 - z).toNat < 2 ^ (D + 1) := by omega
    have hy : (((2 ^ (D + 1) : Nat) : Int) + z).toNat = 2 ^ (D + 1) - 1 - (-1 - z).toNat := by
      omega
    have hs := s2_compl (D + 1) (-1 - z).toNat hw
    rw [if_pos (by omega), if_neg hz, hy, ht]
    simp only [Nat.add_zero]
    omega

/-- One update of `P_D` moves a state with `|z| < 2^D` by at most `D`. -/
theorem signedStep_near (D u : Nat) (z : Int) (hu1 : 1 ≤ u) (hu : u ≤ 2 ^ D)
    (hz1 : -((2 ^ D : Nat) : Int) ≤ z) (hz2 : z < ((2 ^ D : Nat) : Int)) :
    z - D ≤ signedStep D 0 u z ∧ signedStep D 0 u z ≤ z + D := by
  have ht := s2_le_of_lt_pow D (u - 1) (by omega)
  unfold signedStep
  by_cases hz : 0 ≤ z
  · have hs := s2_le_of_lt_pow D z.toNat (by omega)
    rw [if_pos hz]; omega
  · have hs := s2_le_of_lt_pow D (-1 - z).toNat (by omega)
    rw [if_neg hz]; simp only [Nat.add_zero]; omega

/-- **Conjugation.** On `t = 2^D + u`, `u = n, …, 1`, the recurrence at `K = 2^(D+1)`
    near `K` is the recurrence at `D` on `z = y − K`, while the states stay small. -/
theorem signedSeg_conj (D e : Nat) : ∀ n (B : Nat) (z : Int), n ≤ 2 ^ D → B + n * D < 2 ^ D →
    -(B : Int) ≤ z → z ≤ B →
    signedSeg (2 ^ (D + 1)) e (2 ^ D) n (((2 ^ (D + 1) : Nat) : Int) + z) =
      ((2 ^ (D + 1) : Nat) : Int) + signedSeg D 0 0 n z := by
  intro n
  induction n with
  | zero => intro B z _ _ _ _; rfl
  | succ n ih =>
    intro B z hn hB hz1 hz2
    have hmul : (n + 1) * D = n * D + D := Nat.succ_mul n D
    have hpow : 2 ^ (D + 1) = 2 * 2 ^ D := by rw [Nat.pow_succ]; omega
    have hnear := signedStep_near D (n + 1) z (by omega) hn (by omega) (by omega)
    simp only [signedSeg]
    rw [show 2 ^ D + n + 1 = 2 ^ D + (n + 1) by omega,
      descent_identity D (n + 1) e z (by omega) hn (by omega) (by omega), Nat.zero_add]
    exact ih (B + D) _ (by omega) (by omega) (by omega) (by omega)

/-- Size facts at `D = 2^d`, `d ≥ 10`: the descent window `2^(D/2)` with initial
    states `|z| ≤ (8D)^10` stays below `2^D`. -/
theorem window_size (d : Nat) (hd : 10 ≤ d) :
    (8 * 2 ^ d) ^ 10 + 2 ^ (2 ^ d / 2) * 2 ^ d < 2 ^ (2 ^ d) ∧
    20 * 2 ^ d ≤ (8 * 2 ^ d) ^ 10 := by
  have hlin := lin_le_pow d hd
  have h8 : 8 * 2 ^ d = 2 ^ (d + 3) := by rw [Nat.pow_add]; omega
  have hB : (2 ^ (d + 3)) ^ 10 = 2 ^ ((d + 3) * 10) := (Nat.pow_mul 2 (d + 3) 10).symm
  have hd1 : 2 ^ d = 2 ^ (d - 1) * 2 := by
    have e : d = (d - 1) + 1 := by omega
    conv => lhs; rw [e]
    rw [Nat.pow_succ]
  have hhalf : 2 ^ d / 2 = 2 ^ (d - 1) := by rw [hd1, Nat.mul_div_cancel _ (by decide)]
  have hprod : 2 ^ (2 ^ (d - 1)) * 2 ^ d = 2 ^ (2 ^ (d - 1) + d) := (Nat.pow_add 2 _ _).symm
  have hc : 2 ^ (2 ^ d) = 2 ^ (2 ^ d - 2) * 4 := by
    rw [show (4 : Nat) = 2 ^ 2 by rfl, ← Nat.pow_add, show 2 ^ d - 2 + 2 = 2 ^ d by omega]
  have ha : 2 ^ ((d + 3) * 10) ≤ 2 ^ (2 ^ d - 2) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hb : 2 ^ (2 ^ (d - 1) + d) ≤ 2 ^ (2 ^ d - 2) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have h20 : 2 ^ (d + 5) ≤ 2 ^ ((d + 3) * 10) := Nat.pow_le_pow_right (by decide) (by omega)
  have h32 : 2 ^ (d + 5) = 2 ^ d * 32 := by rw [Nat.pow_add]; try rfl
  rw [h8, hB, hhalf, hprod]
  omega

/-! ### Identities of the two successive intervals (eqs. `inner`, `reset`, `above`)

  For `t = (c+1)·K − n`, `K = 2^k`, `c ∈ {1, 2}`, `0 ≤ n < K`: `s(t−1) = 1 + k − s(n)`. -/

theorem time_digit (c k n : Nat) (hc : s2 c = 1) (hn : n < 2 ^ k) :
    s2 (c * 2 ^ k + (2 ^ k - 1 - n)) + s2 n = 1 + k := by
  rw [s2_prefix c k _ (by omega), hc]
  have := s2_compl k n hn
  omega

/-- Eq. `inner`: for `0 ≤ y < K`, `v = K − 1 − y` follows `v' = F(v) + 1 − s(n)`. -/
theorem inner_identity (k e t n : Nat) (y : Int) (hT : s2 (t - 1) + s2 n = 1 + k)
    (hy0 : 0 ≤ y) (hy : y < ((2 ^ k : Nat) : Int)) :
    ((2 ^ k : Nat) : Int) - 1 - signedStep (2 ^ k) e t y =
      diagStep n (((2 ^ k : Nat) : Int) - 1 - y) := by
  have hv : (((2 ^ k : Nat) : Int) - 1 - y).toNat = 2 ^ k - 1 - y.toNat := by omega
  have hs := s2_compl k y.toNat (by omega)
  unfold signedStep diagStep
  rw [if_pos hy0, hv]
  omega

/-- Eq. `reset`: for `y < 0`, `v' = F(−1−y) + s(t−1+e)`. -/
theorem reset_identity (K e t : Nat) (y : Int) (hy : y < 0) :
    (K : Int) - 1 - signedStep K e t y =
      (-1 - y) + (s2 (-1 - y).toNat : Int) + (s2 (t - 1 + e) : Int) := by
  unfold signedStep
  rw [if_neg (by omega)]
  omega

/-- Eq. `above`: for `y = K + z`, `0 ≤ z < K`, `z' = F(z) − k + s(n)`. -/
theorem above_identity (k e t n : Nat) (z : Int) (hT : s2 (t - 1) + s2 n = 1 + k)
    (hz0 : 0 ≤ z) (hz : z < ((2 ^ k : Nat) : Int)) :
    signedStep (2 ^ k) e t (((2 ^ k : Nat) : Int) + z) - ((2 ^ k : Nat) : Int) =
      z + (s2 z.toNat : Int) - k + (s2 n : Int) := by
  have hy : (((2 ^ k : Nat) : Int) + z).toNat = 2 ^ k + z.toNat := by omega
  have hs := s2_add_pow k z.toNat (by omega)
  unfold signedStep
  rw [if_pos (by omega), hy, hs]
  omega

/-! ### Assembly -/

/-! ## Lemma 6 (moved before Section 5, which uses it) -/

/-- Lemma 6 for `k = 2^u + 1`: subtract the pivot `2^u` (resp. `2^(u+1)` for `2k`); the
    excess is dominated by the process at floor `u + 3` and coefficient 2. -/
theorem special_of (u B : Nat) (hu : 1 ≤ u) (hB : RevBound 2 (u + 3) B) (hBu : B ≤ 2 ^ (u - 1)) :
    RevBound 1 (2 ^ u + 1) (9 * (2 ^ u + 1) / 5) ∧
    RevBound 1 (2 * (2 ^ u + 1)) (12 * (2 ^ u + 1)) := by
  have hpu : 2 ^ u = 2 * 2 ^ (u - 1) := by
    have e : u = (u - 1) + 1 := by omega
    conv => lhs; rw [e]
    rw [Nat.pow_succ]; omega
  have hpu1 : 2 ^ (u + 1) = 2 * 2 ^ u := by rw [Nat.pow_succ]; omega
  have hpos := Nat.two_pow_pos (u - 1)
  constructor
  · have h := rev_dominate u (2 ^ u + 1) (u + 3) B 1 2 (by omega) (by omega) (by omega) hB (by omega)
    exact h.mono (by omega)
  · have h := rev_dominate (u + 1) (2 ^ (u + 1) + 2) (u + 3) B 1 2 (by omega) (by omega) (by omega) hB (by omega)
    rw [show 2 ^ (u + 1) + 2 = 2 * (2 ^ u + 1) by omega] at h
    exact h.mono (by omega)

/-- **Lemma 6** for `r ≥ 2` (round 3, §13 uses only these): `k = K_r + 1 = 2^u + 1` with
    `u > 2^63`, so the general part of Lemma 2 applies: `R₁(k) ≤ 1.8k` and `R₁(2k) ≤ 12k`. -/
theorem special (q : Nat) :
    RevBound 1 (Ktow (q + 2) + 1) (9 * (Ktow (q + 2) + 1) / 5) ∧
    RevBound 1 (2 * (Ktow (q + 2) + 1)) (12 * (Ktow (q + 2) + 1)) := by
  rw [Ktow_succ (q + 1)]
  have hbig : 2 ^ 64 ≤ Ktow (q + 1) := by
    rw [Ktow_succ q]
    exact Nat.pow_le_pow_right (by decide) (by have := Ktow_ge q; omega)
  have h63 : 2 ^ 63 < Ktow (q + 1) + 1 + 3 := by
    have : 2 ^ 63 < 2 ^ 64 := by decide
    omega
  have hB := revlem_large 2 (Ktow (q + 1) + 1 + 3) h63 (by decide)
  refine special_of (Ktow (q + 1) + 1) _ (by omega) hB ?_
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem rev_mono_H {b : Int} {H H' M : Nat} (hH : H ≤ H') (h : RevBound b H' M) : RevBound b H M :=
  fun n k hk => Nat.le_trans (runW_mono_H b n hH k hH) (h n k hk)

theorem rev_mono_b {b b' : Int} {H M : Nat} (hb : b ≤ b') (h : RevBound b' H M) : RevBound b H M :=
  fun n k hk => Nat.le_trans (runW_mono H n hb k (Nat.le_refl H)) (h n k hk)

/-- Round 3, §9 for `k = 2^u + 1`: coefficient 0 at the floors `k` and `2k`. Subtracting the pivot
    `2^u` (resp. `2^(u+1)`), eq. (1) dominates the excess by the process at floor `u + 3` and
    coefficient 1. -/
theorem special0_of (u B : Nat) (hu : 1 ≤ u) (hB : RevBound 1 (u + 3) B) (hBu : B ≤ 2 ^ (u - 1)) :
    RevBound 0 (2 ^ u + 1) (9 * (2 ^ u + 1) / 5) ∧
    RevBound 0 (2 * (2 ^ u + 1)) (12 * (2 ^ u + 1)) := by
  have hpu : 2 ^ u = 2 * 2 ^ (u - 1) := by
    have e : u = (u - 1) + 1 := by omega
    conv => lhs; rw [e]
    rw [Nat.pow_succ]; omega
  have hpu1 : 2 ^ (u + 1) = 2 * 2 ^ u := by rw [Nat.pow_succ]; omega
  constructor
  · exact (rev_dominate' u (2 ^ u + 1) (u + 3) B 0 1 (by omega) (by omega) (by omega) hB).mono (by omega)
  · have h := rev_dominate' (u + 1) (2 ^ (u + 1) + 2) (u + 3) B 0 1 (by omega) (by omega) (by omega) hB
    rw [show 2 ^ (u + 1) + 2 = 2 * (2 ^ u + 1) by omega] at h
    exact h.mono (by omega)

/-- **Round 3, §9.** For `k = K_r + 1`, `r ≥ 1`: `R₀(k) ≤ 1.8k`, `R₀(2k) ≤ 12k`, from `rev_mid`
    (`u + 3 ≤ 2^63 + 132`) or `revlem_large`. -/
theorem special0_succ (q : Nat) :
    RevBound 0 (Ktow (q + 1) + 1) (9 * (Ktow (q + 1) + 1) / 5) ∧
    RevBound 0 (2 * (Ktow (q + 1) + 1)) (12 * (Ktow (q + 1) + 1)) := by
  rw [Ktow_succ q]
  have hk := Ktow_ge q
  by_cases h : Ktow q + 1 + 3 ≤ 2 ^ 63 + 132
  · refine special0_of (Ktow q + 1) _ (by omega) (rev_mid _ h) ?_
    have h1 : 2 ^ 63 + 2 ^ 112 ≤ 2 ^ 113 := by decide
    exact Nat.le_trans h1 (pow2_mono (by omega))
  · refine special0_of (Ktow q + 1) _ (by omega) (revlem_large 1 _ (by omega) (by decide)) ?_
    exact pow2_mono (by omega)

/-- `R₀` at the floors `k`, `2k` for every `r`; `r = 0` (`k = 4097 = 2^12 + 1`) from
    `R₁(17) ≤ 2048` (round 3, §4). -/
theorem special0 (r : Nat) :
    RevBound 0 (Ktow r + 1) (9 * (Ktow r + 1) / 5) ∧
    RevBound 0 (2 * (Ktow r + 1)) (12 * (Ktow r + 1)) := by
  match r with
  | 0 =>
    show RevBound 0 (2 ^ 12 + 1) (9 * (2 ^ 12 + 1) / 5) ∧ RevBound 0 (2 * (2 ^ 12 + 1)) (12 * (2 ^ 12 + 1))
    exact special0_of 12 2048 (by decide) (rev_mono_H (by decide) rev_1_17) (by decide)
  | q + 1 => exact special0_succ q

/-! ## Lemmas 4, 5 in the paper's form -/

/-- **Lemma 4 (return to the diagonal).** `B = 2^m`, `0 ≤ a < B`, `a ≤ v_a < B`,
    `a ≤ 56 ∨ v_a ≥ a + 16` ⇒ the first exit from `[0, B)` is upward, at a clock `≤ B`.
    Proved in `DRReturn` (the hypothesis `m ≥ 32` of the paper is not needed). -/
theorem return_diag (m a : Nat) (v : Int) (ha : a < 2 ^ m)
    (hv : (a : Int) ≤ v) (hvB : v < (2 ^ m : Nat)) (hmargin : a ≤ 56 ∨ (a : Int) + 16 ≤ v) :
    ∃ n, a + n ≤ 2 ^ m ∧ ((2 ^ m : Nat) : Int) ≤ diagRun a n v ∧
      ∀ j, j < n → 0 ≤ diagRun a j v ∧ diagRun a j v < (2 ^ m : Nat) :=
  return_of_margin m a v ha hv hvB hmargin

/-- **Lemma 5 (cap).** `m ≥ 32`; if `0 ≤ v_i < B` for `B/2 ≤ i ≤ B`, then `v_B ≤ 7B/8`. -/
theorem cap (m : Nat) (v : Int) (hm : 32 ≤ m)
    (hin : ∀ j, j ≤ 2 ^ m / 2 →
      0 ≤ diagRun (2 ^ m / 2) j v ∧ diagRun (2 ^ m / 2) j v < (2 ^ m : Nat)) :
    8 * diagRun (2 ^ m / 2) (2 ^ m / 2) v ≤ 7 * ((2 ^ m : Nat) : Int) :=
  cap_of m v (by omega) hin

end Cand
end DR

/-
  A096303 proof candidate (`A096303_candidate.tex`, 19 Dec 2026): Lean skeleton.

  Stages 1–3 (HANDOFF "권장 순서" 1–3): the top-level structure, Proposition 7, and
  Lemmas 2, 3, 6 (comparison processes; machinery in `DRCompare`, finite checks in `DRTables`).
  * Section 4, Proposition 7: the step `descent_step` is proved from the analytic hole
    `signed_window` and `P₀(K_r)` (stage 2: the exact descent, i.e. the conjugation of the
    recurrence near `K` to the recurrence at `D = K_r`, is proved). The base `descent_base`
    is `sorry`.
  * Section 5 is split along the paper: the first two intervals push every orbit
    from `[1, N]` into the band (eq. `band`) — `two_intervals` (proved; generic form
    `two_common` in `DRTwo`); the third interval plus `P₁(h)` merges every band point —
    `third_interval` (proved).
  * Everything between those holes and `ConjectureA` is proved here:
    `descent`, `descent_one`, `common_point`, `conjecture_of_commonPoints`, `conjecture`.
  * Lemmas 2, 3, 6 are proved (`revlem_table`, `revlem_mid`, `revlem_large`, `asc`, `special`;
    finite checks by `native_decide`). Lemmas 4, 5 are proved (`return_diag`, `cap`; in `DRReturn`,
    `DRCap`) and used by Section 5.1. The remaining holes are Proposition 7's `descent_base` and
    `signed_window`.

  The parameters (`Ktow`, `hh`, `AA`, `NN`, …) are astronomically large; they are only
  ever unfolded symbolically, never evaluated.
-/
import DRTables
import DRDiagChecks
import DRCap
import DRTwo

namespace DR
namespace Cand

/-! ## Notation of the candidate -/

/-- The tower `K₀ = 1024`, `K_{r+1} = 2^(K_r + 1)`. -/
def Ktow : Nat → Nat
  | 0 => 1024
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
  | zero => exact Nat.le_refl _
  | succ r ih => rw [Ktow_succ]; have := lt_two_pow' (Ktow r + 1); omega

/-- Every `K_r` is a power of two `2^d` with `d ≥ 10`. -/
theorem Ktow_pow (r : Nat) : ∃ d, 10 ≤ d ∧ Ktow r = 2 ^ d := by
  cases r with
  | zero => exact ⟨10, Nat.le_refl _, rfl⟩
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

/-- **Proposition 7, analytic part (hole).** For the step `K = K_{r+1} = 2^k`, `k = K_r + 1`,
    every start of `P_e(K)` is, at time `t = K/2 + 2^(D/2)` (`D = K_r`), at `K + z` with
    `−(8D)^10 ≤ z ≤ 20D`. In the paper: the initial reduction, the two successive intervals
    `t ∈ (K, 3K]` ending in eq. `near`, and the bounds `w ≤ H^9`, `z ≤ 12k` of the exact descent. -/
theorem signed_window (r e : Nat) (he : e ≤ 1) (y : Int)
    (hy1 : -(((8 * Ktow (r + 1)) ^ 10 : Nat) : Int) ≤ y)
    (hy2 : y ≤ ((20 * Ktow (r + 1) : Nat) : Int)) :
    ∃ z : Int,
      signedSeg (Ktow (r + 1)) e (2 ^ Ktow r + 2 ^ (Ktow r / 2))
          (2 ^ (Ktow (r + 1) / 2) - (2 ^ Ktow r + 2 ^ (Ktow r / 2))) y =
        ((Ktow (r + 1) : Nat) : Int) + z ∧
      -(((8 * Ktow r) ^ 10 : Nat) : Int) ≤ z ∧ z ≤ ((20 * Ktow r : Nat) : Int) := by
  sorry

/-- Proposition 7 step, for a fixed `e`, from the window and `P₀(K_r)`. -/
theorem descent_step_e (r e : Nat) (he : e ≤ 1) (hP : Pe 0 (Ktow r)) : Pe e (Ktow (r + 1)) := by
  obtain ⟨d, hd, hD⟩ := Ktow_pow r
  obtain ⟨hsize, h20⟩ := window_size d hd
  have hK : Ktow (r + 1) = 2 ^ (Ktow r + 1) := Ktow_succ r
  have hhalf : Ktow (r + 1) / 2 = 2 ^ Ktow r := by
    rw [hK, Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
  have hsmall : 2 ^ (Ktow r / 2) ≤ 2 ^ Ktow r := Nat.pow_le_pow_right (by decide) (by omega)
  have hU : 2 ^ Ktow r + 2 ^ (Ktow r / 2) ≤ 2 ^ (2 ^ Ktow r) := by
    have h1 : 2 ^ (Ktow r + 1) ≤ 2 ^ (2 ^ Ktow r) :=
      Nat.pow_le_pow_right (by decide) (lt_two_pow' (Ktow r))
    rw [Nat.pow_succ] at h1
    omega
  -- every start ends as the outer segment applied to `K + run_D z`
  have key : ∀ y : Int,
      -(((8 * Ktow (r + 1)) ^ 10 : Nat) : Int) ≤ y → y ≤ ((20 * Ktow (r + 1) : Nat) : Int) →
      ∃ z : Int, -(((8 * Ktow r) ^ 10 : Nat) : Int) ≤ z ∧ z ≤ ((20 * Ktow r : Nat) : Int) ∧
        signedRun (Ktow (r + 1)) e (2 ^ (Ktow (r + 1) / 2)) y =
          signedSeg (Ktow (r + 1)) e 0 (2 ^ Ktow r)
            (((Ktow (r + 1) : Nat) : Int) + signedRun (Ktow r) 0 (2 ^ (Ktow r / 2)) z) := by
    intro y hy1 hy2
    obtain ⟨z, hz, hz1, hz2⟩ := signed_window r e he y hy1 hy2
    refine ⟨z, hz1, hz2, ?_⟩
    have hsplit : 2 ^ (Ktow (r + 1) / 2) = 2 ^ Ktow r + (2 ^ (Ktow r / 2) +
        (2 ^ (Ktow (r + 1) / 2) - (2 ^ Ktow r + 2 ^ (Ktow r / 2)))) := by
      rw [hhalf]; omega
    rw [signedRun_eq_seg, hsplit, signedSeg_split, signedSeg_split, Nat.zero_add, hz,
      signedRun_eq_seg (Ktow r) 0]
    congr 1
    rw [hK]
    rw [hD] at hz1 hz2 hsmall ⊢
    exact signedSeg_conj (2 ^ d) e (2 ^ (2 ^ d / 2)) ((8 * 2 ^ d) ^ 10) z hsmall hsize hz1
      (by omega)
  intro y₁ y₂ h11 h12 h21 h22
  obtain ⟨z₁, a1, b1, e1⟩ := key y₁ h11 h12
  obtain ⟨z₂, a2, b2, e2⟩ := key y₂ h21 h22
  rw [e1, e2, hP z₁ z₂ a1 b1 a2 b2]

/-- **Proposition 7, base.** `P₀(K₀)`; finite check `base` of `verify.py`
    after the initial reduction. -/
theorem descent_base : Pe 0 (Ktow 0) := by
  sorry

/-- **Proposition 7, step.** `P₀(K_r) ⇒ P₀(K_{r+1}) ∧ P₁(K_{r+1})`. -/
theorem descent_step (r : Nat) (h : Pe 0 (Ktow r)) :
    Pe 0 (Ktow (r + 1)) ∧ Pe 1 (Ktow (r + 1)) :=
  ⟨descent_step_e r 0 (by decide) h, descent_step_e r 1 (by decide) h⟩

/-- `P₀(K_r)` for every `r`. -/
theorem descent (r : Nat) : Pe 0 (Ktow r) := by
  induction r with
  | zero => exact descent_base
  | succ r ih => exact (descent_step r ih).1

/-- `P₁(K_{r+1})` for every `r`; this is what Section 5 consumes. -/
theorem descent_one (r : Nat) : Pe 1 (Ktow (r + 1)) :=
  (descent_step r (descent r)).2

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

/-- **Lemma 6.** For `k = K_r + 1`: `R₁(k) ≤ 1.8k` and `R₁(2k) ≤ 12k`.
    `r = 0`: the tables; `r = 1`: pivot `2^1025` and the table `R₂(1028) ≤ 65536`;
    `r ≥ 2`: pivot and the general part of Lemma 2. -/
theorem special (r : Nat) :
    RevBound 1 (Ktow r + 1) (9 * (Ktow r + 1) / 5) ∧
    RevBound 1 (2 * (Ktow r + 1)) (12 * (Ktow r + 1)) := by
  match r with
  | 0 => exact ⟨rev_1025_1.mono (by decide), rev_2050_1.mono (by decide)⟩
  | 1 =>
    rw [Ktow_succ 0, show Ktow 0 = 1024 from rfl]
    have h16 : 65536 ≤ 2 ^ (1024 + 1 - 1) :=
      Nat.le_trans (show 65536 ≤ 2 ^ 16 by decide)
        (Nat.pow_le_pow_right (by decide) (by decide))
    exact special_of (1024 + 1) 65536 (by decide) rev_1028_2 h16
  | q + 2 =>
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

/-! ## The third interval: rows and the signed recurrence (generic in `k`) -/

theorem signedSeg_snoc (K e lo n : Nat) (y : Int) :
    signedSeg K e lo (n + 1) y = signedStep K e (lo + 1) (signedSeg K e (lo + 1) n y) := by
  rw [show n + 1 = 1 + n by omega, signedSeg_split]; rfl

/-- Row `j` of the third interval: the updates `t = A, …, A − j + 1` of eq. `signed`. -/
theorem rowY_succ (K A j : Nat) (y0 : Int) (hj : j < A) :
    signedSeg K 1 (A - (j + 1)) (j + 1) y0 = signedStep K 1 (A - j) (signedSeg K 1 (A - j) j y0) := by
  rw [signedSeg_snoc, show A - (j + 1) + 1 = A - j by omega]

/-- **Bounds in the third interval.** From a band start, the excess over `h` is dominated by the
    reverse process of floor `k` and coefficient 1 (Lemma 6), and the negative coordinate
    `w = −1 − y` by Lemma 3's process of floor `2h`. -/
theorem rows_dom (k h A B : Nat) (hh : h = 2 ^ k) (hA : A = 2 ^ h)
    (hB : RevBound 1 k B) (hBh : B + k + 2 ≤ h) (y0 : Int)
    (hy1 : -(h : Int) - 1 ≤ y0) (hy2 : y0 ≤ (h : Int) + B) :
    ∀ j, 1 ≤ j → j ≤ A →
      ((h : Int) ≤ signedSeg h 1 (A - j) j y0 →
        signedSeg h 1 (A - j) j y0 - h ≤ (runW 1 k h j k : Int)) ∧
      (signedSeg h 1 (A - j) j y0 < 0 →
        -1 - signedSeg h 1 (A - j) j y0 ≤ (ascRun (2 * h) (j - 1) : Int)) := by
  have hh2 : 2 ^ (k + 1) = 2 * h := by rw [Nat.pow_succ, hh]; omega
  have hA1 : 1 ≤ A := by rw [hA]; exact Nat.two_pow_pos _
  have hhA : h < A := by rw [hA]; exact lt_two_pow' h
  intro j
  induction j with
  | zero => intro h0; omega
  | succ j ih =>
    intro _ hjA
    rw [rowY_succ h A j y0 (by omega)]
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · -- the first row
      subst hj0
      show ((h : Int) ≤ signedStep h 1 (A - 0) y0 → _) ∧ (signedStep h 1 (A - 0) y0 < 0 → _)
      simp only [Nat.sub_zero, Nat.zero_add]
      have hs1 : s2 (A - 1) = h := by
        have := s2_compl h 0 (Nat.two_pow_pos h); rw [s2_zero, ← hA] at this; simpa using this
      have hsA : s2 A = 1 := by
        have := s2_add_pow h 0 (Nat.two_pow_pos h); rw [s2_zero, Nat.add_zero, ← hA] at this; exact this
      have hrw0 : 0 ≤ (runW 1 k h 1 k : Int) := Int.ofNat_nonneg _
      rw [show signedSeg h 1 A 0 y0 = y0 from rfl]
      unfold signedStep
      by_cases hpos : 0 ≤ y0
      · rw [if_pos hpos, hs1]
        have := s2_le_of_lt_pow (k + 1) y0.toNat (by omega)
        refine ⟨fun _ => by omega, fun _ => ?_⟩
        show _ ≤ ((ascRun (2 * h) 0 : Nat) : Int)
        simp only [ascRun]; omega
      · rw [if_neg hpos, show A - 1 + 1 = A by omega, hsA]
        have := s2_le_of_lt_pow (k + 1) (-1 - y0).toNat (by omega)
        refine ⟨fun _ => by omega, fun _ => ?_⟩
        show _ ≤ ((ascRun (2 * h) 0 : Nat) : Int)
        simp only [ascRun]; omega
    · obtain ⟨ihP, ihN⟩ := ih (by omega) (by omega)
      generalize signedSeg h 1 (A - j) j y0 = Y at ihP ihN
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at ihN ⊢
      have hZ := hB h (i + 1) (by omega)
      have hZk := runW_ge 1 k h (i + 1) k (Nat.le_refl k)
      have hrun : runW 1 k h (i + 1 + 1) k = revStep 1 k (2 ^ h - 1 - (i + 1)) (runW 1 k h (i + 1) k) := rfl
      have hasc : ascRun (2 * h) (i + 1) = max (2 * h) (G (ascRun (2 * h) i) - s2 i) := rfl
      have hc1 : s2 (A - (i + 1)) + s2 i = h := by
        have := s2_compl h i (by omega)
        rw [show 2 ^ h - 1 - i = A - (i + 1) by omega] at this; exact this
      have hc2 : s2 (A - (i + 1) - 1) ≤ h := s2_le_of_lt_pow h _ (by omega)
      rw [hrun, hasc, show 2 ^ h - 1 - (i + 1) = A - (i + 1) - 1 by omega]
      generalize runW 1 k h (i + 1) k = Z at ihP hZ hZk
      generalize ascRun (2 * h) i = W at ihN
      unfold signedStep revStep
      by_cases hpos : 0 ≤ Y
      · rw [if_pos hpos]
        refine ⟨fun hge => ?_, fun hneg => by omega⟩
        rcases (show Y < (h : Int) ∨ (h : Int) ≤ Y by omega) with hlt | hge'
        · have := s2_le_of_lt_pow k Y.toNat (by omega)
          omega
        · have hz := ihP hge'
          have hs := s2_add_pow k (Y.toNat - h) (by omega)
          rw [← hh, show h + (Y.toNat - h) = Y.toNat by omega] at hs
          have := step_le_G (show Y.toNat - h ≤ Z by omega)
          unfold step at this
          omega
      · rw [if_neg hpos, show A - (i + 1) - 1 + 1 = A - (i + 1) by omega]
        refine ⟨fun hge => by omega, fun hneg => ?_⟩
        have hw := ihN (by omega)
        have := step_le_G (show (-1 - Y).toNat ≤ W by omega)
        unfold step at this
        omega

/-- Digit sum of the row prefix: `s(T·A + j − 1) + s(A − j) = c + 1 + h` for `T = 2^(c+1) − 1`,
    `0 ≤ j < A`; at `j = 0` the prefix is `(T − 1)·A + (A − 1)` (second interval, `s(T − 1) = c`). -/
theorem s2_rowpre (c h T j : Nat) (hT : T + 1 = 2 ^ (c + 1)) (hj : j < 2 ^ h) :
    s2 (T * 2 ^ h + j - 1) + s2 (2 ^ h - j) = c + 1 + h := by
  have hc2 : 2 ^ (c + 1) = 2 * 2 ^ c := by rw [Nat.pow_succ]; omega
  have hsT : s2 T = c + 1 := by
    have := s2_compl (c + 1) 0 (Nat.two_pow_pos _)
    rw [s2_zero, show 2 ^ (c + 1) - 1 - 0 = T by omega] at this; omega
  have hA1 := Nat.two_pow_pos h
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · subst h0
    have hT1 : 1 ≤ T := by have := Nat.two_pow_pos c; omega
    have hmul := Nat.mul_le_mul_right (2 ^ h) hT1
    have e : T * 2 ^ h + 0 - 1 = (T - 1) * 2 ^ h + (2 ^ h - 1) := by
      rw [Nat.sub_mul, Nat.one_mul]; omega
    rw [e, s2_prefix _ h _ (by omega)]
    have hT2 : T - 1 = 2 * (2 ^ c - 1) := by omega
    have hsc : s2 (2 ^ c - 1) = c := by
      have := s2_compl c 0 (Nat.two_pow_pos _); rw [s2_zero] at this; simpa using this
    have hs1 : s2 (2 ^ h - 1) = h := by
      have := s2_compl h 0 (Nat.two_pow_pos _); rw [s2_zero] at this; simpa using this
    have hsA : s2 (2 ^ h - 0) = 1 := by
      have := s2_add_pow h 0 (Nat.two_pow_pos h); rw [s2_zero, Nat.add_zero] at this
      rw [Nat.sub_zero]; exact this
    rw [hT2, s2_even, hsc, hs1, hsA]; omega
  · rw [show T * 2 ^ h + j - 1 = T * 2 ^ h + (j - 1) by omega, s2_prefix T h (j - 1) (by omega), hsT]
    have := s2_compl h (j - 1) (by omega)
    rw [show 2 ^ h - 1 - (j - 1) = 2 ^ h - j by omega] at this
    omega

/-- **One river step in the third interval** (and from the end of the second): the physical point
    `T·A² + jA + y` (`−A ≤ y < A`, `0 ≤ j < A`) goes to `T·A² + (j+1)A + y'`, `y'` from eq. `signed`
    with `K = h`, `e = 1` at time `t = A − j`. -/
theorem phys_step (c h T j X : Nat) (y : Int) (hT : T + 1 = 2 ^ (c + 1))
    (hcA : c + 1 + h = 2 ^ h) (hj : j < 2 ^ h) (hy1 : -((2 ^ h : Nat) : Int) ≤ y)
    (hy2 : y < ((2 ^ h : Nat) : Int))
    (hX : (X : Int) = ((T * 2 ^ h * 2 ^ h + j * 2 ^ h : Nat) : Int) + y) :
    (step X : Int) = ((T * 2 ^ h * 2 ^ h + (j + 1) * 2 ^ h : Nat) : Int) + signedStep h 1 (2 ^ h - j) y := by
  have hc2 : 2 ^ (c + 1) = 2 * 2 ^ c := by rw [Nat.pow_succ]; omega
  have hsT : s2 T = c + 1 := by
    have := s2_compl (c + 1) 0 (Nat.two_pow_pos _)
    rw [s2_zero, show 2 ^ (c + 1) - 1 - 0 = T by omega] at this; omega
  have hsucc : (j + 1) * 2 ^ h = j * 2 ^ h + 2 ^ h := Nat.succ_mul _ _
  have hpre : (T * 2 ^ h + j) * 2 ^ h = T * 2 ^ h * 2 ^ h + j * 2 ^ h := Nat.add_mul _ _ _
  unfold step signedStep
  by_cases hpos : 0 ≤ y
  · rw [if_pos hpos]
    have e : X = (T * 2 ^ h + j) * 2 ^ h + y.toNat := by omega
    rw [e, s2_prefix _ h _ (by omega), s2_prefix T h j hj, hsT]
    have := s2_compl h j hj
    rw [show 2 ^ h - 1 - j = 2 ^ h - j - 1 by omega] at this
    omega
  · rw [if_neg hpos, show 2 ^ h - j - 1 + 1 = 2 ^ h - j by omega]
    have hT1 : 1 ≤ T := by have := Nat.two_pow_pos c; omega
    have hmul := Nat.mul_le_mul_right (2 ^ h) hT1
    have hpre' : (T * 2 ^ h + j - 1) * 2 ^ h = T * 2 ^ h * 2 ^ h + j * 2 ^ h - 2 ^ h := by
      rw [Nat.sub_mul, Nat.one_mul, hpre]
    have hA1 := Nat.two_pow_pos h
    have hM : 2 ^ h ≤ T * 2 ^ h * 2 ^ h := Nat.le_mul_of_pos_left _ (by omega)
    have e : X = (T * 2 ^ h + j - 1) * 2 ^ h + (2 ^ h - 1 - (-1 - y).toNat) := by
      have e0 : X = (T * 2 ^ h * 2 ^ h + j * 2 ^ h - 2 ^ h) + (2 ^ h - 1 - (-1 - y).toNat) := by
        omega
      rw [← hpre'] at e0; exact e0
    rw [e, s2_prefix _ h _ (by omega)]
    have h1 := s2_rowpre c h T j hT hj
    have h2 := s2_compl h (-1 - y).toNat (by omega)
    omega

theorem phys_rows (c h T x0 : Nat) (y0 : Int) (hT : T + 1 = 2 ^ (c + 1)) (hcA : c + 1 + h = 2 ^ h)
    (hx0 : (x0 : Int) = ((T * 2 ^ h * 2 ^ h : Nat) : Int) + y0)
    (hr : ∀ i, i < 2 ^ h → -((2 ^ h : Nat) : Int) ≤ signedSeg h 1 (2 ^ h - i) i y0 ∧
      signedSeg h 1 (2 ^ h - i) i y0 < ((2 ^ h : Nat) : Int)) :
    ∀ j, j ≤ 2 ^ h → (iter step j x0 : Int) =
      ((T * 2 ^ h * 2 ^ h + j * 2 ^ h : Nat) : Int) + signedSeg h 1 (2 ^ h - j) j y0 := by
  intro j
  induction j with
  | zero => intro _; simp only [iter, Nat.zero_mul, Nat.add_zero]; exact hx0
  | succ j ih =>
    intro hj
    rw [iter_succ', rowY_succ h (2 ^ h) j y0 (by omega)]
    exact phys_step c h T j _ _ hT hcA (by omega) (hr j (by omega)).1 (hr j (by omega)).2 (ih (by omega))

/-- **§5.2, generic form.** With `h = 2^k`, `A = 2^h`, `T = 2^(c+1) − 1`, `c + 1 + h = A`, the
    reverse bound `R₁(k) ≤ B` and `P₁(h)`, every start `T·A² + y₀`, `−h − 1 ≤ y₀ ≤ h + B`, reaches
    one common point after `A` steps. -/
theorem third_common (k c T B : Nat) (hk : 10 ≤ k) (hT : T + 1 = 2 ^ (c + 1))
    (hcA : c + 1 + 2 ^ k = 2 ^ 2 ^ k) (hB : RevBound 1 k B) (hB2 : B ≤ 2 * k)
    (hP : Pe 1 (2 ^ k)) :
    ∃ p, ∀ x : Nat, ((T * 2 ^ 2 ^ k * 2 ^ 2 ^ k : Nat) : Int) - ((2 ^ k : Nat) : Int) - 1 ≤ x →
      (x : Int) ≤ ((T * 2 ^ 2 ^ k * 2 ^ 2 ^ k : Nat) : Int) + ((2 ^ k : Nat) : Int) + B →
      OnRiver x p := by
  have hlin := lin_le_pow k hk
  generalize hh : 2 ^ k = h at hcA hP hlin ⊢
  generalize hA : 2 ^ h = A at hcA
  have h2h : 2 ^ (k + 1) = 2 * h := by rw [Nat.pow_succ, hh]; omega
  -- sizes
  have hH3 : (2 * h) ^ 3 = 2 ^ (3 * k + 3) := by rw [← h2h, ← Nat.pow_mul]; congr 1; omega
  have hHA : 2 * (2 * h) ^ 3 ≤ A := by
    have e4 : 2 ^ (3 * k + 4) = 2 * 2 ^ (3 * k + 3) := by
      rw [show 3 * k + 4 = (3 * k + 3) + 1 by omega, Nat.pow_succ]; omega
    rw [hH3, ← hA, ← e4]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hH1 : 2 * h ≤ (2 * h) ^ 3 := by
    have := Nat.pow_le_pow_right (show 0 < 2 * h by omega) (show 1 ≤ 3 by decide); simpa using this
  have h8 : (2 * h) ^ 3 < (8 * h) ^ 10 := by
    have e1 : (8 * h) ^ 3 = 64 * (2 * h) ^ 3 := by
      rw [show 8 * h = 4 * (2 * h) by omega, Nat.mul_pow]
    have e2 : (8 * h) ^ 3 ≤ (8 * h) ^ 10 := Nat.pow_le_pow_right (by omega) (by decide)
    omega
  have hU : 2 * 2 ^ (h / 2) ≤ A := by
    rw [← hA, show 2 * 2 ^ (h / 2) = 2 ^ (h / 2 + 1) by rw [Nat.pow_succ]; omega]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hasc := asc (k + 1) (by omega)
  rw [h2h] at hasc
  refine ⟨((((T * A * A : Nat) : Int) + ((A * A : Nat) : Int) + signedRun h 1 (2 ^ (h / 2)) 0).toNat),
    fun x hx1 hx2 => ?_⟩
  -- the row coordinates of `x`
  have hdom := rows_dom k h A B hh.symm hA.symm hB (by omega) ((x : Int) - ((T * A * A : Nat) : Int))
    (by omega) (by omega)
  have hbd : ∀ i, 1 ≤ i → i ≤ A →
      -1 - ((2 * h) ^ 3 : Nat) ≤ signedSeg h 1 (A - i) i ((x : Int) - ((T * A * A : Nat) : Int)) ∧
      signedSeg h 1 (A - i) i ((x : Int) - ((T * A * A : Nat) : Int)) ≤ (h : Int) + B := by
    intro i hi1 hi2
    obtain ⟨hp, hn⟩ := hdom i hi1 hi2
    have hR := hB h i (by omega)
    have hW := hasc (i - 1)
    constructor
    · by_cases h0 : signedSeg h 1 (A - i) i ((x : Int) - ((T * A * A : Nat) : Int)) < 0
      · have := hn h0; omega
      · omega
    · by_cases h0 : (h : Int) ≤ signedSeg h 1 (A - i) i ((x : Int) - ((T * A * A : Nat) : Int))
      · have := hp h0; omega
      · omega
  have hrows := phys_rows c h T x ((x : Int) - ((T * A * A : Nat) : Int)) hT (by rw [hA]; exact hcA)
    (by rw [hA]; omega) (fun i hi => by
      rw [hA] at hi ⊢
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0; show _ ≤ (x : Int) - _ ∧ (x : Int) - _ < _; omega
      · have := hbd i h0 (by omega); omega) A (by omega)
  rw [hA] at hrows
  -- the final coordinate is the `P₁(h)` output
  have hsplit : signedSeg h 1 0 A ((x : Int) - ((T * A * A : Nat) : Int)) = signedRun h 1 (2 ^ (h / 2))
      (signedSeg h 1 (2 ^ (h / 2)) (A - 2 ^ (h / 2)) ((x : Int) - ((T * A * A : Nat) : Int))) := by
    rw [signedRun_eq_seg]
    have := signedSeg_split h 1 0 (2 ^ (h / 2)) (A - 2 ^ (h / 2)) ((x : Int) - ((T * A * A : Nat) : Int))
    rw [show 2 ^ (h / 2) + (A - 2 ^ (h / 2)) = A by omega, Nat.zero_add] at this
    exact this
  rw [Nat.sub_self, hsplit] at hrows
  have hmid := hbd (A - 2 ^ (h / 2)) (by have := Nat.two_pow_pos (h / 2); omega) (by omega)
  rw [show A - (A - 2 ^ (h / 2)) = 2 ^ (h / 2) by omega] at hmid
  have heq := hP (signedSeg h 1 (2 ^ (h / 2)) (A - 2 ^ (h / 2)) ((x : Int) - ((T * A * A : Nat) : Int)))
    0 (by omega) (by omega) (by omega) (by omega)
  rw [heq] at hrows
  exact ⟨A, by omega⟩

/-! ## Section 5 parameters

  For `r = q + 1 ≥ 1`: `k = K_q + 1`, `h = K_r = 2^k`, `A = 2^h`, `c = A − h − 1`,
  `a = 2^(c−1) − 1`, `N = (4a + 1)·A²`. The three intervals of length `A²` start at `N`;
  the third one starts at `N + 2A²`. -/

def kk (q : Nat) : Nat := Ktow q + 1
def hh (q : Nat) : Nat := 2 ^ kk q
def AA (q : Nat) : Nat := 2 ^ hh q
def cc (q : Nat) : Nat := AA q - hh q - 1
def aa (q : Nat) : Nat := 2 ^ (cc q - 1) - 1
def NN (q : Nat) : Nat := (4 * aa q + 1) * AA q ^ 2
/-- Left end of the third interval, `N + 2A²`. -/
def third (q : Nat) : Nat := NN q + 2 * AA q ^ 2

theorem hh_eq (q : Nat) : hh q = Ktow (q + 1) := rfl

/-- Eq. `band`: `x = N + 2A² + y₀` with `−h−1 ≤ y₀ ≤ h + 1.8k`
    (the last bound written as `5·y₀ ≤ 5h + 9k`). -/
def InBand (q x : Nat) : Prop :=
  third q ≤ x + hh q + 1 ∧ 5 * x ≤ 5 * (third q + hh q) + 9 * kk q

/-! ## Section 5 -/

/-- **§5.1 (first two intervals).** Every orbit from `[1, N]` visits the band.
    Uses Lemmas 2–6 and the late-start estimate. -/
theorem two_intervals (q : Nat) :
    ∀ x, 1 ≤ x → x ≤ NN q → ∃ y, InBand q y ∧ OnRiver x y := by
  have hk : 1024 ≤ Ktow q := Ktow_ge q
  have hhk : hh q = 2 ^ kk q := rfl
  have hAh : AA q = 2 ^ hh q := rfl
  have hlin := lin_le_pow (kk q) (by unfold kk; omega)
  have hlinh := lin_le_pow (hh q) (by rw [hhk]; omega)
  rw [← hAh] at hlinh
  have hc : cc q + 1 + hh q = AA q := by unfold cc; omega
  have ha : aa q + 1 = 2 ^ (cc q - 1) := by
    unfold aa; have := Nat.two_pow_pos (cc q - 1); omega
  have hN : NN q = (4 * aa q + 1) * AA q * AA q := by
    unfold NN; rw [Nat.pow_two, Nat.mul_assoc]
  have hthird : third q = (4 * aa q + 3) * AA q * AA q := by
    unfold third NN
    rw [Nat.pow_two, Nat.mul_assoc (4 * aa q + 3), ← Nat.add_mul]
  intro x hx1 hxN
  obtain ⟨X', hr, hlo, hhi⟩ := two_common (kk q) (cc q) (aa q) (9 * kk q / 5) (by unfold kk; omega)
    (by rw [← hhk, ← hAh]; exact hc) ha (special q).1 (by omega) x hx1
    (by rw [← hhk, ← hAh, ← hN]; exact hxN)
  refine ⟨X', ?_, hr⟩
  rw [← hhk, ← hAh, ← hthird] at hlo hhi
  unfold InBand
  omega

/-- **§5.2 (third interval).** Inside the third interval the band coordinate follows eq.
    `signed` with `K = h`, `e = 1`; `P₁(h)` merges all band points. -/
theorem third_interval (q : Nat) (hP : Pe 1 (hh q)) :
    ∃ p, ∀ y, InBand q y → OnRiver y p := by
  have hk : 1024 ≤ Ktow q := Ktow_ge q
  have hhk : hh q = 2 ^ kk q := rfl
  have hAh : AA q = 2 ^ hh q := rfl
  have hlin := lin_le_pow (kk q) (by unfold kk; omega)
  have hlinh := lin_le_pow (hh q) (by rw [hhk]; omega)
  rw [← hAh] at hlinh
  have hc : cc q + 1 + hh q = AA q := by unfold cc; omega
  have hT : 4 * aa q + 3 + 1 = 2 ^ (cc q + 1) := by
    unfold aa
    have e : 2 ^ (cc q + 1) = 4 * 2 ^ (cc q - 1) := by
      rw [show cc q + 1 = 2 + (cc q - 1) by unfold cc; omega, Nat.pow_add]
    have := Nat.two_pow_pos (cc q - 1)
    omega
  have hthird : third q = (4 * aa q + 3) * AA q * AA q := by
    unfold third NN
    rw [Nat.pow_two, Nat.mul_assoc (4 * aa q + 3), ← Nat.add_mul]
  obtain ⟨p, hp⟩ := third_common (kk q) (cc q) (4 * aa q + 3) (9 * kk q / 5) (by unfold kk; omega) hT
    (by rw [← hhk, ← hAh]; exact hc) (special q).1 (by omega) hP
  refine ⟨p, fun x hx => ?_⟩
  unfold InBand at hx
  rw [← hhk, ← hAh, ← hthird] at hp
  exact hp x (by omega) (by omega)

theorem onRiver_trans {a b c : Nat} (h1 : OnRiver a b) (h2 : OnRiver b c) : OnRiver a c := by
  obtain ⟨i, hi⟩ := h1
  obtain ⟨j, hj⟩ := h2
  exact ⟨i + j, by rw [iter_add, hi, hj]⟩

/-- **§5 conclusion.** All orbits from `[1, N]` share a point. -/
theorem common_point (q : Nat) : ∃ p, ∀ x, 1 ≤ x → x ≤ NN q → OnRiver x p := by
  obtain ⟨p, hp⟩ := third_interval q (by rw [hh_eq]; exact descent_one q)
  refine ⟨p, fun x hx hxN => ?_⟩
  obtain ⟨y, hy, hxy⟩ := two_intervals q x hx hxN
  exact onRiver_trans hxy (hp y hy)

/-- `q ≤ N`, so the Section 5 ranges exhaust all starts. -/
theorem le_NN (q : Nat) : q ≤ NN q := by
  have h1 : q + 1 ≤ hh q := by rw [hh_eq]; exact le_Ktow (q + 1)
  have h2 : hh q < AA q := lt_two_pow' (hh q)
  have hA : 0 < AA q := Nat.two_pow_pos _
  have h3 : AA q ≤ AA q ^ 2 := by
    rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left _ hA
  have h4 : AA q ^ 2 ≤ NN q := Nat.le_mul_of_pos_left _ (by omega)
  omega

/-! ## From common points to the conjecture -/

/-- If every initial segment `[1, N]` of starts, for unboundedly many `N`,
    shares a common point, then every river meets river 1. -/
theorem conjecture_of_commonPoints
    (h : ∀ n0, ∃ N p, n0 ≤ N ∧ ∀ x, 1 ≤ x → x ≤ N → OnRiver x p) : ConjectureA := by
  intro n hn
  obtain ⟨N, p, hN, hall⟩ := h n
  exact ⟨p, hall n hn hN, hall 1 (Nat.le_refl 1) (by omega)⟩

/-- **Theorem 1** of the candidate, modulo the `sorry`s above. -/
theorem conjecture : ConjectureA :=
  conjecture_of_commonPoints fun n0 => by
    obtain ⟨p, hp⟩ := common_point n0
    exact ⟨NN n0, p, le_NN n0, hp⟩

/-! ## Lemmas 2–6

  Lemma 2: `revlem_table` (`DRTables`), `revlem_large` (`DRCompare`), `revlem_mid` (below).
  Lemma 3: `asc` (`DRCap`). Lemma 4: `return_diag` (`DRReturn`). Lemma 5: `cap` (`DRCap`).
  Lemma 6: `special` (below). Lemmas 4, 5 are not yet referenced by `conjecture`. -/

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
  cap_of m v hm hin

end Cand
end DR

/-
  A096303 proof candidate (`A096303_candidate.tex`, 19 Dec 2026): Lean skeleton.

  Stages 1–2 (HANDOFF "권장 순서" 1–2): the top-level structure and Proposition 7.
  * Section 4, Proposition 7: the step `descent_step` is proved from the analytic hole
    `signed_window` and `P₀(K_r)` (stage 2: the exact descent, i.e. the conjugation of the
    recurrence near `K` to the recurrence at `D = K_r`, is proved). The base `descent_base`
    is `sorry`.
  * Section 5 is split along the paper: the first two intervals push every orbit
    from `[1, N]` into the band (eq. `band`) — `two_intervals`, `sorry`; the third
    interval plus `P₁(h)` merges every band point — `third_interval`, `sorry`.
  * Everything between those holes and `ConjectureA` is proved here:
    `descent`, `descent_one`, `common_point`, `conjecture_of_commonPoints`, `conjecture`.
  * Lemmas 2–6 are stated at the end as drafts (`sorry`, not yet used). Their statements
    will be revised when the proofs of the Section 5 holes start consuming them.

  The parameters (`Ktow`, `hh`, `AA`, `NN`, …) are astronomically large; they are only
  ever unfolded symbolically, never evaluated.
-/
import DRCore

namespace DR
namespace Cand

/-! ## Notation of the candidate -/

/-- `G x = max_{u ≤ x} F u`, the cumulative maximum of `F = step`. -/
def G : Nat → Nat
  | 0 => step 0
  | n + 1 => max (G n) (step (n + 1))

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

theorem lin_le_pow (d : Nat) (hd : 10 ≤ d) : 10 * d + 32 ≤ 2 ^ d := by
  obtain ⟨j, rfl⟩ : ∃ j, d = 10 + j := ⟨d - 10, by omega⟩
  clear hd
  induction j with
  | zero => decide
  | succ j ih => rw [← Nat.add_assoc, Nat.pow_succ]; omega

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

/-! ## The diagonal recurrence (eq. `diag`) -/

/-- One step of eq. `diag` at clock `i`: `v' = F(v) + 1 − s(i)` (meaningful for `v ≥ 0`). -/
def diagStep (i : Nat) (v : Int) : Int :=
  v + (s2 v.toNat : Int) + 1 - (s2 i : Int)

/-- `diagRun a n v`: the state at clock `a + n` started from `v` at clock `a`. -/
def diagRun (a : Nat) : Nat → Int → Int
  | 0, v => v
  | n + 1, v => diagRun (a + 1) n (diagStep a v)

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
  sorry

/-- **§5.2 (third interval).** Inside the third interval the band coordinate follows eq.
    `signed` with `K = h`, `e = 1`; `P₁(h)` merges all band points. -/
theorem third_interval (q : Nat) (hP : Pe 1 (hh q)) :
    ∃ p, ∀ y, InBand q y → OnRiver y p := by
  sorry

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

/-! ## Drafts: Lemmas 2–6 (statements only, not yet used)

  These fix the vocabulary for stages 2–4. They are not referenced by `conjecture`. -/

/-- One update of eq. `rev`: `Y ← max(H, G(Y) + b − s(i))`. -/
def revStep (b : Int) (H i Y : Nat) : Nat :=
  (max (H : Int) ((G Y : Int) + b - (s2 i : Int))).toNat

/-- The first `k` updates `i = 2^n − 1, 2^n − 2, …` of eq. `rev`, started at `H`. -/
def revPrefix (b : Int) (H n : Nat) : Nat → Nat
  | 0 => H
  | k + 1 => revStep b H (2 ^ n - 1 - k) (revPrefix b H n k)

/-- `R_b(H) ≤ M`: every intermediate and final value over every depth `n` is at most `M`. -/
def RevBound (b : Int) (H M : Nat) : Prop :=
  ∀ n k, k ≤ 2 ^ n → revPrefix b H n k ≤ M

/-- **Lemma 2 (general part).** `⌈log H⌉ ≥ 64`, `b ≤ 2` ⇒ `R_b(H) ≤ 2^(H/4)`. -/
theorem revlem_large (b : Int) (H : Nat) (hH : 2 ^ 63 < H) (hb : b ≤ 2) :
    RevBound b H (2 ^ (H / 4)) := by
  sorry

/-- **Lemma 2 (table).** The five fixed-point checks of `reverse` in `verify.py`. -/
theorem revlem_table :
    RevBound 1 128 512 ∧ RevBound 2 128 4096 ∧ RevBound 1 1025 1844 ∧
    RevBound 1 2050 8192 ∧ RevBound 2 1028 65536 := by
  sorry

/-- **Lemma 2 (moderate floors).** `H ≤ 2^63` ⇒ `R₁(H) ≤ max(8192, 2H) + 4096`. -/
theorem revlem_mid (H : Nat) (h2 : 2 ≤ H) (hH : H ≤ 2 ^ 63) :
    RevBound 1 H (max 8192 (2 * H) + 4096) := by
  sorry

/-- The forward process of Lemma 3: `Z₀ = H`, `Z_{i+1} = max(H, G(Z_i) − s(i))`. -/
def ascRun (H : Nat) : Nat → Nat
  | 0 => H
  | i + 1 => max H (G (ascRun H i) - s2 i)

/-- **Lemma 3.** `H = 2^p`, `p ≥ 2` ⇒ `Z_i ≤ H³` for all `i`. -/
theorem asc (p : Nat) (hp : 2 ≤ p) : ∀ i, ascRun (2 ^ p) i ≤ (2 ^ p) ^ 3 := by
  sorry

/-- **Lemma 4 (return to the diagonal).** `B = 2^m`, `m ≥ 32`, `0 ≤ a < B`, `a ≤ v_a < B`,
    `a ≤ 56 ∨ v_a ≥ a + 16` ⇒ the first exit from `[0, B)` is upward, at a clock `≤ B`. -/
theorem return_diag (m a : Nat) (v : Int) (hm : 32 ≤ m) (ha : a < 2 ^ m)
    (hv : (a : Int) ≤ v) (hvB : v < (2 ^ m : Nat)) (hmargin : a ≤ 56 ∨ (a : Int) + 16 ≤ v) :
    ∃ n, a + n ≤ 2 ^ m ∧ ((2 ^ m : Nat) : Int) ≤ diagRun a n v ∧
      ∀ j, j < n → 0 ≤ diagRun a j v ∧ diagRun a j v < (2 ^ m : Nat) := by
  sorry

/-- **Lemma 5 (cap).** `m ≥ 32`; if `0 ≤ v_i < B` for `B/2 ≤ i ≤ B`, then `v_B ≤ 7B/8`. -/
theorem cap (m : Nat) (v : Int) (hm : 32 ≤ m)
    (hin : ∀ j, j ≤ 2 ^ m / 2 →
      0 ≤ diagRun (2 ^ m / 2) j v ∧ diagRun (2 ^ m / 2) j v < (2 ^ m : Nat)) :
    8 * diagRun (2 ^ m / 2) (2 ^ m / 2) v ≤ 7 * ((2 ^ m : Nat) : Int) := by
  sorry

/-- **Lemma 6.** For `k = K_r + 1`: `R₁(k) ≤ 1.8k` and `R₁(2k) ≤ 12k`. -/
theorem special (r : Nat) :
    RevBound 1 (Ktow r + 1) (9 * (Ktow r + 1) / 5) ∧
    RevBound 1 (2 * (Ktow r + 1)) (12 * (Ktow r + 1)) := by
  sorry

end Cand
end DR

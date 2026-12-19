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
import DRTables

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

  These fix the vocabulary for stages 3–4. They are not referenced by `conjecture`.
  `G`, the pivot identity, the reverse process (`revStep`, `runW`, `RevBound`) and the
  table part of Lemma 2 (`revlem_table`) are proved in `DRCompare` / `DRTables`. -/

/-- **Lemma 2 (general part).** `⌈log H⌉ ≥ 64`, `b ≤ 2` ⇒ `R_b(H) ≤ 2^(H/4)`. -/
theorem revlem_large (b : Int) (H : Nat) (hH : 2 ^ 63 < H) (hb : b ≤ 2) :
    RevBound b H (2 ^ (H / 4)) := by
  sorry

/-- **Lemma 2 (moderate floors).** `H ≤ 2^63` ⇒ `R₁(H) ≤ max(8192, 2H) + 4096`:
    pivot at the least power of two `P ≥ max(8192, H)`, excess dominated by `R₂(128) ≤ 4096`. -/
theorem revlem_mid (H : Nat) (h2 : 2 ≤ H) (hH : H ≤ 2 ^ 63) :
    RevBound 1 H (max 8192 (2 * H) + 4096) := by
  obtain ⟨a, ha1, hXa, haX⟩ := pow2_above (max 8192 H) (by omega)
  have hpa : 2 ^ a = 2 * 2 ^ (a - 1) := by
    have e : a = (a - 1) + 1 := by omega
    conv => lhs; rw [e]
    rw [Nat.pow_succ]; omega
  -- 13 ≤ a ≤ 64
  have h13 : 13 ≤ a := by
    rcases Nat.lt_or_ge a 13 with h | h
    · have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show a ≤ 12 by omega)
      have : (2 : Nat) ^ 12 = 4096 := by decide
      omega
    · exact h
  have h64 : a ≤ 64 := by
    rcases Nat.lt_or_ge 64 a with h | h
    · have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 63 ≤ a - 1 by omega)
      omega
    · exact h
  have h4096 : 4096 < 2 ^ a := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) h13
    have : (2 : Nat) ^ 13 = 8192 := by decide
    omega
  have h := rev_dominate a H 128 4096 1 2 (by omega) (by omega) (by decide) rev_128_2 h4096
  apply h.mono
  -- 2^a ≤ max(8192, 2H)
  rcases Nat.lt_or_ge 8192 H with hH8 | hH8
  · omega
  · have : a ≤ 13 := by
      rcases Nat.lt_or_ge 13 a with h' | h'
      · have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 13 ≤ a - 1 by omega)
        have : (2 : Nat) ^ 13 = 8192 := by decide
        omega
      · exact h'
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) this
    have : (2 : Nat) ^ 13 = 8192 := by decide
    omega

theorem seven_le_pow (q : Nat) (hq : 6 ≤ q) : 7 * q + 11 ≤ 2 ^ q := by
  obtain ⟨j, rfl⟩ : ∃ j, q = 6 + j := ⟨q - 6, by omega⟩
  clear hq
  induction j with
  | zero => decide
  | succ j ih => rw [← Nat.add_assoc, Nat.pow_succ]; omega

/-- Parameters of Lemma 3 at `p ≥ 16`: `p' = ⌈log₂(3p)⌉` (up to the exact power). -/
theorem asc_params (p : Nat) (hp : 16 ≤ p) :
    ∃ p', 2 ≤ p' ∧ p' + 1 ≤ p ∧ 3 * p < 2 ^ p' ∧ 7 * p' + 4 ≤ 3 * p := by
  have h1 := @Nat.lt_log2_self (3 * p)
  have h2 := Nat.log2_self_le (show 3 * p ≠ 0 by omega)
  generalize Nat.log2 (3 * p) = q at h1 h2
  have hq5 : 5 ≤ q := by
    rcases Nat.lt_or_ge q 5 with h | h
    · have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show q + 1 ≤ 5 by omega)
      have : (2 : Nat) ^ 5 = 32 := by decide
      omega
    · exact h
  have hqp : q + 2 < p := by
    rcases Nat.lt_or_ge q (p - 2) with h | h
    · omega
    · have := Nat.pow_le_pow_right (show 0 < 2 by decide) h
      have := lin_le_pow (p - 2) (by omega)
      omega
  refine ⟨q + 1, by omega, by omega, h1, ?_⟩
  rcases Nat.lt_or_ge q 6 with h | h
  · omega
  · have := seven_le_pow q h; omega

/-- **Lemma 3, induction step at `p ≥ 16`.** Pivot `P = 2^(3p−1)`, `J = 6p' + 2`: first
    crossing up to time `2^J`; on each `[2^j, 2^(j+1))` the excess over `P` is dominated by
    the process at floor `2^p'`, which is back at its floor by time `2^j`. -/
theorem asc_step (p p' : Nat) (hp : 16 ≤ p) (h2 : 2 ≤ p')
    (h3 : 3 * p < 2 ^ p') (h7 : 7 * p' + 4 ≤ 3 * p)
    (IH : ∀ i, ascRun (2 ^ p') i ≤ (2 ^ p') ^ 3) : ∀ i, ascRun (2 ^ p) i ≤ (2 ^ p) ^ 3 := by
  have hL : (2 ^ p') ^ 3 = 2 ^ (3 * p') := by rw [← Nat.pow_mul, Nat.mul_comm]
  have hH3 : (2 ^ p) ^ 3 = 2 ^ (3 * p) := by rw [← Nat.pow_mul, Nat.mul_comm]
  rw [hL] at IH
  rw [hH3]
  have pw := fun (a b : Nat) (h : a ≤ b) => Nat.pow_le_pow_right (show 0 < 2 by decide) h
  have pred : ∀ n, 1 ≤ n → 2 ^ n = 2 * 2 ^ (n - 1) := by
    intro n hn
    have e : n = (n - 1) + 1 := by omega
    conv => lhs; rw [e]
    rw [Nat.pow_succ]; omega
  have hP2 := pred (3 * p) (by omega)
  have hP1 : 2 ^ (3 * p - 1) = 2 * 2 ^ (3 * p - 2) := by
    rw [pred (3 * p - 1) (by omega), show 3 * p - 1 - 1 = 3 * p - 2 by omega]
  have hHle := pw p (3 * p - 2) (by omega)
  have hpos := Nat.two_pow_pos (3 * p - 2)
  have hLle := pw (3 * p') (3 * p - 2) (by omega)
  have hpp' := pw p' (3 * p') (by omega)
  have hL1 : 2 ^ (3 * p' + 1) = 2 * 2 ^ (3 * p') := by rw [Nat.pow_succ]; omega
  have hJ : 3 * p * 2 ^ (6 * p' + 2) ≤ 2 ^ (3 * p - 2) := by
    have e : 2 ^ p' * 2 ^ (6 * p' + 2) = 2 ^ (7 * p' + 2) := by
      rw [← Nat.pow_add]; congr 1; omega
    have := Nat.mul_le_mul_right (2 ^ (6 * p' + 2)) (Nat.le_of_lt h3)
    have := pw (7 * p' + 2) (3 * p - 2) (by omega)
    omega
  -- first crossing: increments ≤ 3p below 2^(3p)
  have first : ∀ i, 2 ^ p + 3 * p * i < 2 ^ (3 * p) → ascRun (2 ^ p) i ≤ 2 ^ p + 3 * p * i := by
    intro i
    induction i with
    | zero => intro _; simp [ascRun]
    | succ i ih =>
      intro h
      have e : 3 * p * (i + 1) = 3 * p * i + 3 * p := Nat.mul_succ _ _
      have hz := ih (by omega)
      have hG := G_le_add (ascRun (2 ^ p) i) (3 * p) (by omega)
      simp only [ascRun]
      omega
  -- the small process is back at its floor at every time 2^j, j ≥ 6p' + 2
  have ret : ∀ j, 6 * p' + 2 ≤ j → ascRun (2 ^ p') (2 ^ j) ≤ 2 ^ p' := by
    intro j hj
    have hLj := pw (3 * p') j (by omega)
    have key : ∀ m, m ≤ 2 ^ (3 * p') →
        ascRun (2 ^ p') (2 ^ j - 2 ^ (3 * p') + m) ≤ max (2 ^ p') (2 ^ (3 * p') - m) := by
      intro m
      induction m with
      | zero => intro _; have := IH (2 ^ j - 2 ^ (3 * p')); simp only [Nat.add_zero]; omega
      | succ m ih =>
        intro hm
        have hX := ih (by omega)
        rw [show 2 ^ j - 2 ^ (3 * p') + (m + 1) = (2 ^ j - 2 ^ (3 * p') + m) + 1 by omega]
        simp only [ascRun]
        have hw := s2_le_of_lt_pow (3 * p') (2 ^ (3 * p') - 1 - m) (by omega)
        have hc := s2_compl j (2 ^ (3 * p') - 1 - m) (by omega)
        rw [show 2 ^ j - 1 - (2 ^ (3 * p') - 1 - m) = 2 ^ j - 2 ^ (3 * p') + m by omega] at hc
        generalize ascRun (2 ^ p') (2 ^ j - 2 ^ (3 * p') + m) = X at hX ⊢
        have hG := G_le_add X (3 * p' + 1) (by omega)
        omega
    have := key (2 ^ (3 * p')) (Nat.le_refl _)
    rw [show 2 ^ j - 2 ^ (3 * p') + 2 ^ (3 * p') = 2 ^ j by omega] at this
    omega
  -- inside [2^j, 2^(j+1)): the excess over P = 2^(3p−1) is dominated by the small process
  have interval : ∀ j, 6 * p' + 2 ≤ j → ascRun (2 ^ p) (2 ^ j) ≤ 2 ^ (3 * p - 1) + 2 ^ p' →
      ∀ t, t ≤ 2 ^ j → ascRun (2 ^ p) (2 ^ j + t) ≤ 2 ^ (3 * p - 1) + ascRun (2 ^ p') t := by
    intro j hj h0 t
    induction t with
    | zero => intro _; exact h0
    | succ t ih =>
      intro ht
      have hZ := ih (by omega)
      have hX := IH t
      rw [← Nat.add_assoc]
      simp only [ascRun]
      rw [s2_add_pow j t (by omega)]
      generalize ascRun (2 ^ p) (2 ^ j + t) = Z at hZ ⊢
      generalize ascRun (2 ^ p') t = X at hZ hX ⊢
      have hGZ : G Z ≤ G (1 * 2 ^ (3 * p - 1) + X) := G_mono (by omega)
      rw [pivot 1 (3 * p - 1) X (Nat.le_refl 1) (by omega), Nat.one_mul, s2_pow] at hGZ
      have hGP := G_pow_sub_one (3 * p - 1)
      omega
  have dbl : ∀ e, ascRun (2 ^ p) (2 ^ (6 * p' + 2 + e)) ≤ 2 ^ (3 * p - 1) + 2 ^ p' := by
    intro e
    induction e with
    | zero => have := first (2 ^ (6 * p' + 2)) (by omega); simp only [Nat.add_zero]; omega
    | succ e ih =>
      have hj : 2 ^ (6 * p' + 2 + (e + 1)) = 2 ^ (6 * p' + 2 + e) + 2 ^ (6 * p' + 2 + e) := by
        rw [← Nat.add_assoc, Nat.pow_succ]; omega
      rw [hj]
      have := interval _ (by omega) ih _ (Nat.le_refl _)
      have := ret (6 * p' + 2 + e) (by omega)
      omega
  intro i
  by_cases hi : i ≤ 2 ^ (6 * p' + 2)
  · have hm := Nat.mul_le_mul_left (3 * p) hi
    have := first i (by omega)
    omega
  · have hi0 : i ≠ 0 := by intro h; rw [h] at hi; exact hi (Nat.zero_le _)
    have h1 := Nat.log2_self_le hi0
    have h2 := @Nat.lt_log2_self i
    generalize Nat.log2 i = j at h1 h2
    have hj2 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ]; omega
    have hjJ : 6 * p' + 2 ≤ j := by
      rcases Nat.lt_or_ge j (6 * p' + 2) with h | h
      · have := pw (j + 1) (6 * p' + 2) (by omega); omega
      · exact h
    have h0 := dbl (j - (6 * p' + 2))
    rw [show 6 * p' + 2 + (j - (6 * p' + 2)) = j by omega] at h0
    have := interval j hjJ h0 (i - 2 ^ j) (by omega)
    rw [show 2 ^ j + (i - 2 ^ j) = i by omega] at this
    have := IH (i - 2 ^ j)
    omega

/-- **Lemma 3.** `H = 2^p`, `p ≥ 2` ⇒ `Z_i ≤ H³` for all `i`: strong induction on `p`;
    the cases `p ≤ 15` are the `forward` checks (`asc_small`, `native_decide`). -/
theorem asc (p : Nat) (hp : 2 ≤ p) : ∀ i, ascRun (2 ^ p) i ≤ (2 ^ p) ^ 3 := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    by_cases h : p ≤ 15
    · exact asc_small p hp h
    · obtain ⟨p', h2, hpp, h3, h7⟩ := asc_params p (by omega)
      exact asc_step p p' (by omega) h2 h3 h7 (ih p' (by omega) h2)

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

end Cand
end DR

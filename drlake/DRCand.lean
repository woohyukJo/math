/-
  A096303 proof candidate (`A096303_candidate.tex`, 19 Dec 2026): Lean skeleton.

  Stage 1 (HANDOFF "권장 순서" 1): the top-level structure.
  * Section 4, Proposition 7 (`descent_base`, `descent_step`) is `sorry`.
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

/-! ## Proposition 7 (descent) -/

/-- **Proposition 7, base.** `P₀(K₀)`; finite check `base` of `verify.py`
    after the initial reduction. -/
theorem descent_base : Pe 0 (Ktow 0) := by
  sorry

/-- **Proposition 7, step.** `P₀(K_r) ⇒ P₀(K_{r+1}) ∧ P₁(K_{r+1})`. -/
theorem descent_step (r : Nat) (h : Pe 0 (Ktow r)) :
    Pe 0 (Ktow (r + 1)) ∧ Pe 1 (Ktow (r + 1)) := by
  sorry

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

/-- One step of eq. `diag` at clock `i`: `v' = F(v) + 1 − s(i)` (meaningful for `v ≥ 0`). -/
def diagStep (i : Nat) (v : Int) : Int :=
  v + (s2 v.toNat : Int) + 1 - (s2 i : Int)

/-- `diagRun a n v`: the state at clock `a + n` started from `v` at clock `a`. -/
def diagRun (a : Nat) : Nat → Int → Int
  | 0, v => v
  | n + 1, v => diagRun (a + 1) n (diagStep a v)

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

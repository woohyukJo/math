/-
  A096303 proof candidate, Section 3: the diagonal recurrence (eq. `diag`)
  `v_{i+1} = F(v_i) + 1 − s(i)` and the local identities used in Lemmas 4 and 5.
-/
import DRCompare

namespace DR
namespace Cand

/-- One step of eq. `diag` at clock `i`: `v' = F(v) + 1 − s(i)` (meaningful for `v ≥ 0`). -/
def diagStep (i : Nat) (v : Int) : Int :=
  v + (s2 v.toNat : Int) + 1 - (s2 i : Int)

/-- `diagRun a n v`: the state at clock `a + n` started from `v` at clock `a`. -/
def diagRun (a : Nat) : Nat → Int → Int
  | 0, v => v
  | n + 1, v => diagRun (a + 1) n (diagStep a v)

theorem diagRun_add (a m : Nat) : ∀ n v, diagRun a (m + n) v = diagRun (a + m) n (diagRun a m v) := by
  induction m generalizing a with
  | zero => intro n v; simp [diagRun]
  | succ m ih =>
    intro n v
    rw [Nat.add_right_comm]
    simp only [diagRun]
    rw [ih, show a + 1 + m = a + (m + 1) by omega]

/-- On the diagonal the recurrence follows it: `v_i = i ⇒ v_{i+1} = i + 1`. -/
theorem diag_diagonal (i : Nat) : diagStep i (i : Int) = i + 1 := by
  unfold diagStep; simp; omega

/-! ## Local frame at a highest differing bit

  `C = P·2^k` with `P = 2Q + 1` odd, i.e. `C = Q·2^(k+1) + 2^k`; clock `i = C − u`,
  `1 ≤ u ≤ 2^k`, or `i = C + j`, `j < 2^k`; state `v = C + z`, `0 ≤ z < 2^k`, or `v = C − r`,
  `1 ≤ r ≤ 2^k`. We write `r = C − v`. -/

theorem s2_below_C (Q k x : Nat) (hx1 : 1 ≤ x) (hx : x ≤ 2 ^ k) :
    s2 (Q * 2 ^ (k + 1) + 2 ^ k - x) + s2 (x - 1) = s2 Q + k := by
  have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
  rw [show Q * 2 ^ (k + 1) + 2 ^ k - x = Q * 2 ^ (k + 1) + (2 ^ k - 1 - (x - 1)) by omega,
    s2_prefix Q (k + 1) _ (by omega)]
  have := s2_compl k (x - 1) (by omega)
  omega

theorem s2_above_C (Q k z : Nat) (hz : z < 2 ^ k) :
    s2 (Q * 2 ^ (k + 1) + 2 ^ k + z) = s2 Q + 1 + s2 z := by
  have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
  rw [Nat.add_assoc, s2_prefix Q (k + 1) _ (by omega), s2_add_pow k z hz]
  omega

/-- **Eq. `cliff`.** From `v_i = C + z` at `i = C − u`: `r_{i+1} = k − 2 − s(u−1) − F(z)`. -/
theorem diag_cliff (Q k u z : Nat) (hu1 : 1 ≤ u) (hu : u ≤ 2 ^ k) (hz : z < 2 ^ k) :
    ((Q * 2 ^ (k + 1) + 2 ^ k : Nat) : Int) -
        diagStep (Q * 2 ^ (k + 1) + 2 ^ k - u) ((Q * 2 ^ (k + 1) + 2 ^ k + z : Nat) : Int) =
      (k : Int) - 2 - s2 (u - 1) - (z + s2 z) := by
  have h1 := s2_below_C Q k u hu1 hu
  have h2 := s2_above_C Q k z hz
  unfold diagStep
  rw [Int.toNat_ofNat, h2]
  omega

/-- **Eq. `below`.** From `v_i = C − r`, `1 ≤ r ≤ 2^k`, at `i = C − u`:
    `r_{i+1} = F(r − 1) − s(u − 1)`. -/
theorem diag_below (Q k u r : Nat) (hu1 : 1 ≤ u) (hu : u ≤ 2 ^ k) (hr1 : 1 ≤ r) (hr : r ≤ 2 ^ k) :
    ((Q * 2 ^ (k + 1) + 2 ^ k : Nat) : Int) -
        diagStep (Q * 2 ^ (k + 1) + 2 ^ k - u) ((Q * 2 ^ (k + 1) + 2 ^ k - r : Nat) : Int) =
      ((r - 1 : Nat) : Int) + s2 (r - 1) - s2 (u - 1) := by
  have h1 := s2_below_C Q k u hu1 hu
  have h2 := s2_below_C Q k r hr1 hr
  unfold diagStep
  rw [Int.toNat_ofNat]
  omega

/-- **Eq. `after`, `r > 0`.** At `i = C + j`, from `v = C − r`, `1 ≤ r ≤ 2^k`:
    `r' = r − k + s(r − 1) + s(j)`. -/
theorem diag_after_pos (Q k j r : Nat) (hj : j < 2 ^ k) (hr1 : 1 ≤ r) (hr : r ≤ 2 ^ k) :
    ((Q * 2 ^ (k + 1) + 2 ^ k : Nat) : Int) -
        diagStep (Q * 2 ^ (k + 1) + 2 ^ k + j) ((Q * 2 ^ (k + 1) + 2 ^ k - r : Nat) : Int) =
      (r : Int) - k + s2 (r - 1) + s2 j := by
  have h1 := s2_above_C Q k j hj
  have h2 := s2_below_C Q k r hr1 hr
  unfold diagStep
  rw [Int.toNat_ofNat, h1]
  omega

/-- **Eq. `after`, `r ≤ 0`.** At `i = C + j`, from `v = C + w`, `0 ≤ w < 2^k`:
    `r' = −w − 1 − s(w) + s(j)` (with `r = −w`). -/
theorem diag_after_nonpos (Q k j w : Nat) (hj : j < 2 ^ k) (hw : w < 2 ^ k) :
    ((Q * 2 ^ (k + 1) + 2 ^ k : Nat) : Int) -
        diagStep (Q * 2 ^ (k + 1) + 2 ^ k + j) ((Q * 2 ^ (k + 1) + 2 ^ k + w : Nat) : Int) =
      -(w : Int) - 1 - s2 w + s2 j := by
  have h1 := s2_above_C Q k j hj
  have h2 := s2_above_C Q k w hw
  unfold diagStep
  rw [Int.toNat_ofNat, h1, h2]
  omega

/-! ## Eqs. `R` and `gap` (Lemma 4, large carries; proved in `DRCarry`)

  Eq. `R`: from `R = 0`, `R ← max(k − 2, G(max(0, R − 1))) − s(j)` for `j = k + 15, …, 0`;
  `M` is the maximum and `R_*` the last value. Eq. `gap`: `M < 4k`, `R_* + 2·bits(M) + 4 ≤ 2k`. -/

def carryStep (g : Nat → Nat) (k j : Nat) (R : Int) : Int :=
  max ((k : Int) - 2) (g (R - 1).toNat : Int) - (s2 j : Int)

/-- Updates `j = n − 1, …, 0` from `(R, M)`; returns `(R_*, M)`. -/
def carryFrom (g : Nat → Nat) (k : Nat) : Nat → Int → Int → Int × Int
  | 0, R, M => (R, M)
  | j + 1, R, M => carryFrom g k j (carryStep g k j R) (max M (carryStep g k j R))

/-- `bits(M) = 1 + ⌊log₂ M⌋` for `M ≥ 1`. -/
def bitsI (M : Int) : Nat := Nat.log2 M.toNat + 1

/-- Eq. `gap` for one `k`. -/
def CarryGap (k : Nat) : Prop :=
  (carryFrom G k (k + 16) 0 0).2 < 4 * k ∧
    (carryFrom G k (k + 16) 0 0).1 + 2 * bitsI (carryFrom G k (k + 16) 0 0).2 + 4 ≤ 2 * k

theorem carryFrom_M_ge (g : Nat → Nat) (k : Nat) : ∀ j R M, M ≤ (carryFrom g k j R M).2 := by
  intro j
  induction j with
  | zero => intro R M; exact Int.le_refl _
  | succ j ih => intro R M; simp only [carryFrom]; exact Int.le_trans (by omega) (ih _ _)

/-! ## The check `early` (evaluated in `DRShort`) -/

/-- Eq. `diag` from `v` at clock `i ≤ 6` (`0 ≤ v < i`): by time 109 the state either leaves
    upward at a clock `< 56` (`v_t ≥ t`) or lands in `[−6, 0)`, staying in `[0, t)` before. -/
def EarlyExit (i : Nat) (v : Int) : Prop :=
  ∃ n, i + n ≤ 109 ∧ (∀ j, j < n → 0 ≤ diagRun i j v ∧ diagRun i j v < i + j) ∧
    ((-6 ≤ diagRun i n v ∧ diagRun i n v < 0) ∨ ((i + n : Nat) ≤ diagRun i n v ∧ i + n < 56))

def earlyLoop : Nat → Nat → Int → Bool
  | 0, _, _ => false
  | f + 1, t, v =>
    if 0 ≤ v ∧ v < t then decide (t < 109) && earlyLoop f (t + 1) (diagStep t v)
    else decide (t ≤ 109) && decide ((-6 ≤ v ∧ v < 0) ∨ ((t : Int) ≤ v ∧ t < 56))

theorem earlyLoop_sound : ∀ f t v, earlyLoop f t v = true → EarlyExit t v := by
  intro f
  induction f with
  | zero => intro t v h; simp [earlyLoop] at h
  | succ f ih =>
    intro t v h
    simp only [earlyLoop] at h
    split at h
    · rename_i hin
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨n, hn, hpre, hex⟩ := ih _ _ h.2
      refine ⟨n + 1, by omega, fun j hj => ?_, ?_⟩
      · cases j with
        | zero => simp only [diagRun]; omega
        | succ j =>
          simp only [diagRun]
          have := hpre j (by omega)
          exact ⟨this.1, by omega⟩
      · simp only [diagRun]
        rw [show t + (n + 1) = t + 1 + n by omega]
        exact hex
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      refine ⟨0, by omega, fun j hj => absurd hj (Nat.not_lt_zero _), ?_⟩
      simp only [diagRun, Nat.add_zero]
      exact h.2

/-! ## The exceptional predecessors (Lemma 4; checked in `DRShort`)

  Predecessors in `[0, 128)` of the state 60 at clock 64, at clocks 63 down to 56. -/

def predSet : Nat → List Int
  | 64 => [60]
  | 63 => [64]
  | 62 => [66]
  | 61 => [67, 68]
  | 60 => [67, 68]
  | 59 => [69]
  | 58 => [69]
  | 57 => [69]
  | _ => []

/-! ## Translation by a common prefix, and the checkpoint from `cliff` -/

/-- A common prefix `Q·2^(k+1)` of clock and state does not change eq. `diag`. -/
theorem diagStep_shift (Q k i v : Nat) (hi : i < 2 ^ (k + 1)) (hv : v < 2 ^ (k + 1)) :
    diagStep (Q * 2 ^ (k + 1) + i) ((Q * 2 ^ (k + 1) + v : Nat) : Int) =
      ((Q * 2 ^ (k + 1) : Nat) : Int) + diagStep i v := by
  unfold diagStep
  rw [Int.toNat_ofNat, Int.toNat_ofNat, s2_prefix Q (k + 1) v hv, s2_prefix Q (k + 1) i hi]
  omega

/-- Runs translate while clocks and states stay in `[0, 2^(k+1))`. -/
theorem diagRun_shift (Q k : Nat) : ∀ n i (v : Int),
    (∀ t, t < n → 0 ≤ diagRun i t v ∧ diagRun i t v < ((2 ^ (k + 1) : Nat) : Int) ∧
      i + t < 2 ^ (k + 1)) →
    diagRun (Q * 2 ^ (k + 1) + i) n (((Q * 2 ^ (k + 1) : Nat) : Int) + v) =
      ((Q * 2 ^ (k + 1) : Nat) : Int) + diagRun i n v := by
  intro n
  induction n with
  | zero => intro i v _; rfl
  | succ n ih =>
    intro i v h
    obtain ⟨h0, h1, h2⟩ := h 0 (by omega)
    simp only [diagRun, Nat.add_zero] at h0 h1 h2 ⊢
    have e : ((Q * 2 ^ (k + 1) : Nat) : Int) + v = ((Q * 2 ^ (k + 1) + v.toNat : Nat) : Int) := by
      omega
    rw [e, diagStep_shift Q k i v.toNat h2 (by omega), show (v.toNat : Int) = v by omega,
      show Q * 2 ^ (k + 1) + i + 1 = Q * 2 ^ (k + 1) + (i + 1) by omega]
    apply ih
    intro t ht
    have := h (t + 1) (by omega)
    simp only [diagRun] at this
    exact ⟨this.1, this.2.1, by omega⟩

/-- From `cliff`: if `u ≥ k − 1` or `z ≥ k − 2`, the next time is a checkpoint (`v ≥ i`). -/
theorem cliff_checkpoint (Q k u z : Nat) (hu1 : 1 ≤ u) (hu : u ≤ 2 ^ k) (hz : z < 2 ^ k)
    (hc : k ≤ u + 1 ∨ k ≤ z + 2) :
    ((Q * 2 ^ (k + 1) + 2 ^ k - u + 1 : Nat) : Int) ≤
      diagStep (Q * 2 ^ (k + 1) + 2 ^ k - u) ((Q * 2 ^ (k + 1) + 2 ^ k + z : Nat) : Int) := by
  have h := diag_cliff Q k u z hu1 hu hz
  have hC : u ≤ Q * 2 ^ (k + 1) + 2 ^ k := by omega
  omega

/-! ## Small passages (Lemma 4, small carries `k ≤ 8`; proved in `DRShort`)

  Local frame `C = 2^k`: from `i = C − u`, `v = C + z` (`1 ≤ u ≤ k`, `0 ≤ z ≤ k`), after the first
  step either `v ≥ i`, or the run stays in `[0, 2C)` with lag `i − v ≤ 36` until a checkpoint by
  clock `C + 5`, except the single state `k = 6`, `(i, v) = (64, 60)`, reached only from
  `u = 1, z = 0`. -/

def ShortPass (k C : Nat) (exc : Prop) (i : Nat) (v : Int) : Prop :=
  ∃ n, (∀ t, t < n → 0 ≤ diagRun i t v ∧ diagRun i t v < ((2 * C : Nat) : Int) ∧ i + t < 2 * C ∧
      diagRun i t v < ((i + t : Nat) : Int) ∧ ((i + t : Nat) : Int) - diagRun i t v ≤ 36 ∧
      i + t < C + 5) ∧
    ((((i + n : Nat) : Int) ≤ diagRun i n v ∧ 0 ≤ diagRun i n v ∧
        diagRun i n v < ((2 * C : Nat) : Int)) ∨
      (exc ∧ k = 6 ∧ i + n = 64 ∧ diagRun i n v = 60))

end Cand
end DR

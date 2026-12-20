/-
  A096303, round 3, §7: small carries `k ≤ 8` and the exceptional predecessors, by hand.

  After a loss at the first step (`r = C − v`, eq. `cliff`): `u − 1 < r ≤ k − 2`, so `k ≥ 3`.
  Before `C`, `r' = F(r − 1) − s(u − 1)` (eq. `below`) stays `≤ b` (`b = k − 2`, or 3 at `k = 6`
  outside the single input `u = 1, z = 0`); at `C` the bound is `G(b − 1) ≤ k − 1`. Eq. `after`
  then gives a checkpoint by `C + 5` (`short_small`).

  The predecessors of the exceptional state lie in the window `[f − 7, f]` of `F(x) = f`
  (`inv_table`); only that window is evaluated.
-/
import DRCarry

namespace DR
namespace Cand

theorem s2_le_one_of_le_two (x : Nat) (hx : x ≤ 2) : s2 x ≤ 1 := by
  have h : ∀ x, x ≤ 2 → s2c x ≤ 1 := by decide
  rw [← s2c_eq]; exact h x hx

theorem s2_le_two_of_le_six (x : Nat) (hx : x ≤ 6) : s2 x ≤ 2 := by
  have h : ∀ x, x ≤ 6 → s2c x ≤ 2 := by decide
  rw [← s2c_eq]; exact h x hx

/-! ## Building a `ShortPass` one step at a time -/

theorem sp_done {k C : Nat} {exc : Prop} {i : Nat} {v : Int} (h1 : (i : Int) ≤ v) (h2 : 0 ≤ v)
    (h3 : v < ((2 * C : Nat) : Int)) : ShortPass k C exc i v :=
  ⟨0, fun t ht => absurd ht (Nat.not_lt_zero _), Or.inl ⟨by simpa [diagRun] using h1, h2, h3⟩⟩

theorem sp_cons {k C : Nat} {exc : Prop} {i : Nat} {v : Int}
    (h : 0 ≤ v ∧ v < ((2 * C : Nat) : Int) ∧ i < 2 * C ∧ v < (i : Int) ∧ (i : Int) - v ≤ 36 ∧
      i < C + 5)
    (hn : ShortPass k C exc (i + 1) (diagStep i v)) : ShortPass k C exc i v := by
  obtain ⟨n, hpre, hfin⟩ := hn
  refine ⟨n + 1, fun t ht => ?_, ?_⟩
  · cases t with
    | zero => simp only [diagRun, Nat.add_zero]; omega
    | succ t =>
      have := hpre t (by omega)
      simp only [diagRun]
      rw [show i + (t + 1) = i + 1 + t by omega]
      exact this
  · simp only [diagRun]
    rw [show i + (n + 1) = i + 1 + n by omega]
    exact hfin

theorem sp_eq {k C : Nat} {exc : Prop} {i i' : Nat} {v v' : Int} (hi : i = i') (hv : v = v')
    (h : ShortPass k C exc i' v') : ShortPass k C exc i v := by subst hi hv; exact h

/-! ## The local identities in the frame `C = 2^k` -/

theorem below0 (k u r : Nat) (hu1 : 1 ≤ u) (hu : u ≤ 2 ^ k) (hr1 : 1 ≤ r) (hr : r ≤ 2 ^ k) :
    diagStep (2 ^ k - u) ((2 ^ k - r : Nat) : Int) =
      ((2 ^ k : Nat) : Int) - (((r - 1 : Nat) : Int) + s2 (r - 1) - s2 (u - 1)) := by
  have h := diag_below 0 k u r hu1 hu hr1 hr
  simp only [Nat.zero_mul, Nat.zero_add] at h
  omega

theorem after_pos0 (k j r : Nat) (hj : j < 2 ^ k) (hr1 : 1 ≤ r) (hr : r ≤ 2 ^ k) :
    diagStep (2 ^ k + j) ((2 ^ k - r : Nat) : Int) =
      ((2 ^ k : Nat) : Int) - ((r : Int) - k + s2 (r - 1) + s2 j) := by
  have h := diag_after_pos 0 k j r hj hr1 hr
  simp only [Nat.zero_mul, Nat.zero_add] at h
  omega

theorem after_nonpos0 (k j w : Nat) (hj : j < 2 ^ k) (hw : w < 2 ^ k) :
    diagStep (2 ^ k + j) ((2 ^ k + w : Nat) : Int) =
      ((2 ^ k : Nat) : Int) - (-(w : Int) - 1 - s2 w + s2 j) := by
  have h := diag_after_nonpos 0 k j w hj hw
  simp only [Nat.zero_mul, Nat.zero_add] at h
  omega

theorem cliff0 (k u z : Nat) (hu1 : 1 ≤ u) (hu : u ≤ 2 ^ k) (hz : z < 2 ^ k) :
    diagStep (2 ^ k - u) ((2 ^ k + z : Nat) : Int) =
      ((2 ^ k : Nat) : Int) - ((k : Int) - 2 - s2 (u - 1) - (z + s2 z)) := by
  have h := diag_cliff 0 k u z hu1 hu hz
  simp only [Nat.zero_mul, Nat.zero_add] at h
  omega

theorem pow_small (k : Nat) (h3 : 3 ≤ k) (h8 : k ≤ 8) : 2 * k + 2 ≤ 2 ^ k ∧ 2 ^ k ≤ 256 := by
  rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 by omega)
    with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-! ## After `C` -/

/-- From `v_C = C − r` with `−k ≤ r ≤ k − 1` (and `r ≤ min(k − 2, 3)` when `k ≤ 6`), eq. `after`
    gives a checkpoint at `C`, `C + 1`, `C + 2` or `C + 5`. -/
theorem after_C (k : Nat) (exc : Prop) (r : Int) (hk3 : 3 ≤ k) (hk8 : k ≤ 8)
    (hlo : -(k : Int) ≤ r) (hr : r ≤ k - 1) (hr6 : k ≤ 6 → r ≤ k - 2 ∧ r ≤ 3) :
    ShortPass k (2 ^ k) exc (2 ^ k) (((2 ^ k : Nat) : Int) - r) := by
  obtain ⟨hP1, hP2⟩ := pow_small k hk3 hk8
  have hPi : (2 * (k : Int) + 2) ≤ ((2 ^ k : Nat) : Int) := by exact_mod_cast hP1
  by_cases hr0 : r ≤ 0
  · exact sp_done (by omega) (by omega) (by omega)
  obtain ⟨rn, rfl⟩ : ∃ rn : Nat, r = rn := ⟨r.toNat, by omega⟩
  have hs : s2 (rn - 1) ≤ 2 := s2_le_two_of_le_six _ (by omega)
  have hs6 : k ≤ 6 → s2 (rn - 1) ≤ 1 := fun h => s2_le_one_of_le_two _ (by have := hr6 h; omega)
  have e1 := after_pos0 k 0 rn (by omega) (by omega) (by omega)
  rw [Nat.add_zero, s2_zero] at e1
  have hv : ((2 ^ k : Nat) : Int) - (rn : Int) = ((2 ^ k - rn : Nat) : Int) := by omega
  rw [hv]
  apply sp_cons (by omega)
  rw [e1]
  have s1 : s2 1 = 1 := s2_val 1 1 (by decide)
  have s2' : s2 2 = 1 := s2_val 2 1 (by decide)
  have s3 : s2 3 = 2 := s2_val 3 2 (by decide)
  have s4 : s2 4 = 1 := s2_val 4 1 (by decide)
  have s11 : s2 (1 - 1) = 0 := s2_zero
  generalize hr1 : (rn : Int) - k + s2 (rn - 1) + 0 = r1
  by_cases hneg : r1 < 0
  · exact sp_done (by omega) (by omega) (by omega)
  have hk7 : 7 ≤ k := by
    rcases Nat.lt_or_ge k 7 with h | h
    · have := hs6 (by omega); have := hr6 (by omega); omega
    · exact h
  by_cases hone : r1 = 1
  · subst hone
    rw [show ((2 ^ k : Nat) : Int) - 1 = ((2 ^ k - 1 : Nat) : Int) by omega]
    apply sp_cons (by omega)
    rw [after_pos0 k 1 1 (by omega) (by omega) (by omega)]
    have s0 := s2_zero
    exact sp_done (by omega) (by omega) (by omega)
  have hz : r1 = 0 := by omega
  subst hz
  have s0 := s2_zero
  refine sp_eq (i' := 2 ^ k + 1) (v' := ((2 ^ k + 0 : Nat) : Int)) rfl (by omega) ?_
  apply sp_cons (by omega)
  rw [after_nonpos0 k 1 0 (by omega) (by omega)]
  refine sp_eq (i' := 2 ^ k + 2) (v' := ((2 ^ k + 0 : Nat) : Int)) (by omega) (by omega) ?_
  apply sp_cons (by omega)
  rw [after_nonpos0 k 2 0 (by omega) (by omega)]
  refine sp_eq (i' := 2 ^ k + 3) (v' := ((2 ^ k + 0 : Nat) : Int)) (by omega) (by omega) ?_
  apply sp_cons (by omega)
  rw [after_nonpos0 k 3 0 (by omega) (by omega)]
  refine sp_eq (i' := 2 ^ k + 4) (v' := ((2 ^ k - 1 : Nat) : Int)) (by omega) (by omega) ?_
  apply sp_cons (by omega)
  rw [after_pos0 k 4 1 (by omega) (by omega) (by omega)]
  exact sp_done (by omega) (by omega) (by omega)

/-! ## Before `C` -/

theorem before_C (k b : Nat) (exc : Prop) (hk3 : 3 ≤ k) (hk8 : k ≤ 8) (hb : b ≤ 7)
    (hbG : G (b - 1) ≤ b + 1) (hbA : G (b - 1) ≤ k - 1)
    (hbA6 : k ≤ 6 → G (b - 1) ≤ k - 2 ∧ G (b - 1) ≤ 3) :
    ∀ u', 1 ≤ u' → u' ≤ k → ∀ r : Nat, 1 ≤ r → r ≤ b → u' < r →
      ShortPass k (2 ^ k) exc (2 ^ k - u') ((2 ^ k - r : Nat) : Int) := by
  obtain ⟨hP1, hP2⟩ := pow_small k hk3 hk8
  have hPi : (2 * (k : Int) + 2) ≤ ((2 ^ k : Nat) : Int) := by exact_mod_cast hP1
  intro u'
  induction u' with
  | zero => intro h; omega
  | succ n ih =>
    intro _ hu r hr1 hrb hur
    have e := below0 k (n + 1) r (by omega) (by omega) hr1 (by omega)
    have hG : step (r - 1) ≤ G (b - 1) := step_le_G (by omega)
    unfold step at hG
    have hsu := s2_le_of_lt_pow k n (by omega)
    simp only [Nat.add_sub_cancel] at e
    apply sp_cons (by omega)
    rw [e, show 2 ^ k - (n + 1) + 1 = 2 ^ k - n by omega]
    rcases Nat.eq_zero_or_pos n with hn0 | hn0
    · subst hn0
      rw [s2_zero, Nat.sub_zero]
      have hA := hbA6
      exact after_C k exc _ hk3 hk8 (by omega) (by omega) (fun h => by have := hA h; omega)
    · have hs1 := s2_pos n hn0
      by_cases hc : ((r - 1 : Nat) : Int) + s2 (r - 1) - s2 n ≤ n
      · exact sp_done (by omega) (by omega) (by omega)
      · obtain ⟨r', hr'⟩ : ∃ r' : Nat, ((r - 1 : Nat) : Int) + s2 (r - 1) - s2 n = r' :=
          ⟨(((r - 1 : Nat) : Int) + s2 (r - 1) - s2 n).toNat, by omega⟩
        rw [hr', show ((2 ^ k : Nat) : Int) - (r' : Int) = ((2 ^ k - r' : Nat) : Int) by omega]
        exact ih hn0 (by omega) r' (by omega) (by omega) (by omega)

/-! ## Small carries -/

/-- **Small carries `k ≤ 8`** (replaces the check `short` there). -/
theorem short_small : ∀ k u z, 1 ≤ k → k ≤ 8 → 1 ≤ u → u ≤ k → u ≤ 2 ^ k → z ≤ k → z < 2 ^ k →
    ((2 ^ k - u + 1 : Nat) : Int) ≤ diagStep (2 ^ k - u) ((2 ^ k + z : Nat) : Int) ∨
    (3 ≤ k ∧ ShortPass k (2 ^ k) (k = 6 ∧ u = 1 ∧ z = 0) (2 ^ k - u + 1)
      (diagStep (2 ^ k - u) ((2 ^ k + z : Nat) : Int))) := by
  intro k u z hk1 hk8 hu1 huk hu hzk hz
  have e := cliff0 k u z hu1 hu hz
  by_cases hloss : ((2 ^ k - u + 1 : Nat) : Int) ≤ diagStep (2 ^ k - u) ((2 ^ k + z : Nat) : Int)
  · exact Or.inl hloss
  right
  rw [e] at hloss ⊢
  have hk3 : 3 ≤ k := by omega
  refine ⟨hk3, ?_⟩
  obtain ⟨hP1, hP2⟩ := pow_small k hk3 hk8
  generalize hr : (k : Int) - 2 - s2 (u - 1) - (z + s2 z) = r at hloss ⊢
  have hsz : z + s2 z = 0 ∨ 2 ≤ z + s2 z := by
    rcases Nat.eq_zero_or_pos z with h | h
    · subst h; rw [s2_zero]; omega
    · have := s2_pos z h; omega
  by_cases hexc : k = 6 ∧ u = 1 ∧ z = 0
  · obtain ⟨rfl, rfl, rfl⟩ := hexc
    have h4 : r = 4 := by simp [s2_zero] at hr; omega
    subst h4
    exact ⟨0, fun t ht => absurd ht (Nat.not_lt_zero _),
      Or.inr ⟨⟨rfl, rfl, rfl⟩, rfl, by decide, by show ((2 ^ 6 : Nat) : Int) - 4 = 60; decide⟩⟩
  rcases Nat.lt_or_ge u 2 with hu2 | hu2
  · have hu' : u = 1 := by omega
    subst hu'
    rw [s2_zero] at hr
    rw [show 2 ^ k - 1 + 1 = 2 ^ k by omega]
    exact after_C k _ r hk3 hk8 (by omega) (by omega) (fun h => by
      rcases Nat.lt_or_ge k 6 with h6 | h6
      · omega
      · have : z ≠ 0 := fun hz0 => hexc ⟨by omega, rfl, hz0⟩
        omega)
  · have hsu := s2_pos (u - 1) (by omega)
    obtain ⟨rn, rfl⟩ : ∃ rn : Nat, r = rn := ⟨r.toNat, by omega⟩
    rw [show ((2 ^ k : Nat) : Int) - (rn : Int) = ((2 ^ k - rn : Nat) : Int) by omega,
      show 2 ^ k - u + 1 = 2 ^ k - (u - 1) by omega]
    have g0 := G_val 0 0 (by decide +kernel)
    have g1 := G_val 1 2 (by decide +kernel)
    have g2 := G_val 2 3 (by decide +kernel)
    have g4 := G_val 4 5 (by decide +kernel)
    have g5 := G_val 5 7 (by decide +kernel)
    by_cases h6 : k = 6
    · subst h6
      exact before_C 6 3 _ (by decide) (by decide) (by decide) (by show G 2 ≤ _; omega)
          (by show G 2 ≤ _; omega) (fun _ => by show G 2 ≤ _ ∧ G 2 ≤ _; omega) (u - 1) (by omega) (by omega) rn (by omega) (by omega) (by omega)
    · rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 7 ∨ k = 8 by omega) with rfl | rfl | rfl | rfl | rfl
      · exact before_C 3 1 _ (by decide) (by decide) (by decide) (by show G 0 ≤ _; omega)
          (by show G 0 ≤ _; omega) (fun _ => by show G 0 ≤ _ ∧ G 0 ≤ _; omega) (u - 1) (by omega) (by omega) rn (by omega) (by omega) (by omega)
      · exact before_C 4 2 _ (by decide) (by decide) (by decide) (by show G 1 ≤ _; omega)
          (by show G 1 ≤ _; omega) (fun _ => by show G 1 ≤ _ ∧ G 1 ≤ _; omega) (u - 1) (by omega) (by omega) rn (by omega) (by omega) (by omega)
      · exact before_C 5 3 _ (by decide) (by decide) (by decide) (by show G 2 ≤ _; omega)
          (by show G 2 ≤ _; omega) (fun _ => by show G 2 ≤ _ ∧ G 2 ≤ _; omega) (u - 1) (by omega) (by omega) rn (by omega) (by omega) (by omega)
      · exact before_C 7 5 _ (by decide) (by decide) (by decide) (by show G 4 ≤ _; omega)
          (by show G 4 ≤ _; omega) (fun _ => by show G 4 ≤ _ ∧ G 4 ≤ _; omega) (u - 1) (by omega) (by omega) rn (by omega) (by omega) (by omega)
      · exact before_C 8 6 _ (by decide) (by decide) (by decide) (by show G 5 ≤ _; omega)
          (by show G 5 ≤ _; omega) (fun _ => by show G 5 ≤ _ ∧ G 5 ≤ _; omega) (u - 1) (by omega) (by omega) rn (by omega) (by omega) (by omega)

/-! ## The exceptional predecessors -/

/-- `diagStep` through `s2c`, for evaluation in a window. -/
def diagStepc (i x : Nat) : Int := (x : Int) + (s2c x : Int) + 1 - (s2c i : Int)

theorem predSet_bounds (l : Nat) (x : Int) (h1 : 56 ≤ l) (h2 : l ≤ 64) (h : x ∈ predSet l) :
    60 ≤ x ∧ x ≤ 69 := by
  rcases (show l = 56 ∨ l = 57 ∨ l = 58 ∨ l = 59 ∨ l = 60 ∨ l = 61 ∨ l = 62 ∨ l = 63 ∨ l = 64 by omega)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [predSet] at h <;> omega

/-- **Predecessors of the exceptional state.** In `[0, 128)`, the predecessors of 60 at clock 64
    are `{64}, {66}, {67, 68}, {67, 68}, {69}, {69}, {69}, ∅` at clocks `63, …, 56`. A target in
    `[60, 69]` forces `F(x) ∈ [59, 74]`, hence `x ∈ [52, 74]`, the only window evaluated. -/
theorem inv_table : ∀ t (x : Nat), 56 ≤ t → t < 64 → x < 128 →
    (diagStep t x ∈ predSet (t + 1) ↔ (x : Int) ∈ predSet t) := by
  intro t x h1 h2 hx
  have hw0 : ∀ a, a < 8 → ∀ b, b < 23 →
      (diagStepc (56 + a) (52 + b) ∈ predSet (56 + a + 1) ↔ ((52 + b : Nat) : Int) ∈ predSet (56 + a)) := by
    decide
  have hw : ∀ t, 56 ≤ t → t < 64 → ∀ x, 52 ≤ x → x ≤ 74 →
      (diagStepc t x ∈ predSet (t + 1) ↔ (x : Int) ∈ predSet t) := by
    intro t h1 h2 x h3 h4
    have := hw0 (t - 56) (by omega) (x - 52) (by omega)
    rwa [show 56 + (t - 56) = t by omega, show 52 + (x - 52) = x by omega] at this
  have hc : diagStep t x = diagStepc t x := by
    unfold diagStep diagStepc; rw [Int.toNat_ofNat, s2c_eq, s2c_eq]
  have hsx := s2_le_of_lt_pow 7 x (by omega)
  have hst := s2_le_of_lt_pow 6 t (by omega)
  by_cases hwin : 52 ≤ x ∧ x ≤ 74
  · rw [hc]; exact hw t h1 h2 x hwin.1 hwin.2
  · constructor
    · intro h
      have := predSet_bounds (t + 1) _ (by omega) (by omega) h
      unfold diagStep at this; rw [Int.toNat_ofNat] at this
      omega
    · intro h
      have := predSet_bounds t _ (by omega) (by omega) h
      omega

/-! ## The check `early` in the kernel -/

/-- `diagStep` through `s2c`. -/
def diagStepI (i : Nat) (v : Int) : Int := v + (s2c v.toNat : Int) + 1 - (s2c i : Int)

def earlyLoopc : Nat → Nat → Int → Bool
  | 0, _, _ => false
  | f + 1, t, v =>
    if 0 ≤ v ∧ v < t then decide (t < 109) && earlyLoopc f (t + 1) (diagStepI t v)
    else decide (t ≤ 109) && decide ((-6 ≤ v ∧ v < 0) ∨ ((t : Int) ≤ v ∧ t < 56))

theorem earlyLoopc_eq : ∀ f t v, earlyLoopc f t v = earlyLoop f t v := by
  intro f
  induction f with
  | zero => intro _ _; rfl
  | succ f ih =>
    intro t v
    have e : diagStepI t v = diagStep t v := by unfold diagStepI diagStep; rw [s2c_eq, s2c_eq]
    simp only [earlyLoopc, earlyLoop, ih, e]

/-- **`early`.** Every `0 ≤ v < i ≤ 6` exits by time 109 as described: 21 orbits of at most
    109 steps, evaluated by the kernel. -/
theorem early_all : ∀ i (x : Nat), 1 ≤ i → i ≤ 6 → x < i → EarlyExit i x := by
  have h : ∀ a : Nat, a < 6 → ∀ x : Nat, x < a + 1 → earlyLoopc 120 (a + 1) x = true := by
    decide +kernel
  intro i x h1 h6 hx
  have := h (i - 1) (by omega) x (by omega)
  rw [show i - 1 + 1 = i by omega, earlyLoopc_eq] at this
  exact earlyLoop_sound _ _ _ this

end Cand
end DR

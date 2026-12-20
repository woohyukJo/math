/-
  Digest 1 — Diagonal recurrence (Section 3, eq. `diag`), local frame identities,
  and sound finite checkers (`carry`, `early`, `inv`, `cap`, `short`).
-/
import Compare

namespace DR
namespace Cand

/-! ## Diagonal recurrence `v_{i+1} = F(v_i) + 1 − s₂(i)` -/

def diagStep (i : Nat) (v : Int) : Int :=
  v + (s2 v.toNat : Int) + 1 - (s2 i : Int)

def diagRun (a : Nat) : Nat → Int → Int
  | 0, v => v
  | n + 1, v => diagRun (a + 1) n (diagStep a v)

theorem diagRun_add (a m : Nat) : ∀ n v, diagRun a (m + n) v = diagRun (a + m) n (diagRun a m v) := by
  induction m generalizing a with
  | zero => intro n v; simp [diagRun]
  | succ m ih =>
    intro n v; rw [Nat.add_right_comm]; simp only [diagRun]
    rw [ih, show a + 1 + m = a + (m + 1) by omega]

theorem diag_diagonal (i : Nat) : diagStep i (i : Int) = i + 1 := by
  unfold diagStep; simp; omega

/-! ## Local frame at a highest differing bit: `C = Q·2^(k+1) + 2^k` -/

abbrev frameC (Q k : Nat) : Nat := Q * 2 ^ (k + 1) + 2 ^ k

theorem s2_below_C (Q k x : Nat) (hx1 : 1 ≤ x) (hx : x ≤ 2 ^ k) :
    s2 (frameC Q k - x) + s2 (x - 1) = s2 Q + k := by
  have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
  rw [show frameC Q k - x = Q * 2 ^ (k + 1) + (2 ^ k - 1 - (x - 1)) by unfold frameC; omega,
      s2_prefix Q (k + 1) _ (by omega)]
  have := s2_compl k (x - 1) (by omega); omega

theorem s2_above_C (Q k z : Nat) (hz : z < 2 ^ k) :
    s2 (frameC Q k + z) = s2 Q + 1 + s2 z := by
  have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
  unfold frameC; rw [Nat.add_assoc, s2_prefix Q (k + 1) _ (by omega), s2_add_pow k z hz]; omega

theorem diag_cliff (Q k u z : Nat) (hu1 : 1 ≤ u) (hu : u ≤ 2 ^ k) (hz : z < 2 ^ k) :
    (frameC Q k : Int) - diagStep (frameC Q k - u) ((frameC Q k + z : Nat) : Int) =
      (k : Int) - 2 - s2 (u - 1) - (z + s2 z) := by
  have h1 := s2_below_C Q k u hu1 hu; have h2 := s2_above_C Q k z hz
  unfold diagStep; rw [Int.toNat_ofNat, h2]; omega

theorem diag_below (Q k u r : Nat) (hu1 : 1 ≤ u) (hu : u ≤ 2 ^ k) (hr1 : 1 ≤ r) (hr : r ≤ 2 ^ k) :
    (frameC Q k : Int) - diagStep (frameC Q k - u) ((frameC Q k - r : Nat) : Int) =
      ((r - 1 : Nat) : Int) + s2 (r - 1) - s2 (u - 1) := by
  have h1 := s2_below_C Q k u hu1 hu; have h2 := s2_below_C Q k r hr1 hr
  have : 2 ^ k ≤ frameC Q k := by unfold frameC; omega
  unfold diagStep; rw [Int.toNat_ofNat]; omega

theorem diag_after_pos (Q k j r : Nat) (hj : j < 2 ^ k) (hr1 : 1 ≤ r) (hr : r ≤ 2 ^ k) :
    (frameC Q k : Int) - diagStep (frameC Q k + j) ((frameC Q k - r : Nat) : Int) =
      (r : Int) - k + s2 (r - 1) + s2 j := by
  have h1 := s2_above_C Q k j hj; have h2 := s2_below_C Q k r hr1 hr
  have : 2 ^ k ≤ frameC Q k := by unfold frameC; omega
  unfold diagStep; rw [Int.toNat_ofNat, h1]; omega

theorem diag_after_nonpos (Q k j w : Nat) (hj : j < 2 ^ k) (hw : w < 2 ^ k) :
    (frameC Q k : Int) - diagStep (frameC Q k + j) ((frameC Q k + w : Nat) : Int) =
      -(w : Int) - 1 - s2 w + s2 j := by
  have h1 := s2_above_C Q k j hj; have h2 := s2_above_C Q k w hw
  unfold diagStep; rw [Int.toNat_ofNat, h1, h2]; omega

/-! ## Finite check `carry` (Lemma 4, `32 ≤ k < 4096`) -/

def carryStep (g : Nat → Nat) (k j : Nat) (R : Int) : Int :=
  max ((k : Int) - 2) (g (R - 1).toNat : Int) - (s2 j : Int)

def carryFrom (g : Nat → Nat) (k : Nat) : Nat → Int → Int → Int × Int
  | 0, R, M => (R, M)
  | j + 1, R, M => carryFrom g k j (carryStep g k j R) (max M (carryStep g k j R))

def bitsI (M : Int) : Nat := Nat.log2 M.toNat + 1

def CarryGap (k : Nat) : Prop :=
  (carryFrom G k (k + 16) 0 0).2 < 4 * k ∧
    (carryFrom G k (k + 16) 0 0).1 + 2 * bitsI (carryFrom G k (k + 16) 0 0).2 + 4 ≤ 2 * k

theorem carryFrom_M_ge (g : Nat → Nat) (k : Nat) : ∀ j R M, M ≤ (carryFrom g k j R M).2
  | 0, _, _ => Int.le_refl _
  | j + 1, R, M => Int.le_trans (by omega) (carryFrom_M_ge g k j (carryStep g k j R) (max M (carryStep g k j R)))

theorem carryFrom_congr (k : Nat) : ∀ j R M, R ≤ M →
    (carryFrom w17 k j R M).2 < 2 ^ 17 → carryFrom G k j R M = carryFrom w17 k j R M
  | 0, _, _, _, _ => rfl
  | j + 1, R, M, hRM, hfin => by
    simp only [carryFrom] at hfin ⊢
    have hge := carryFrom_M_ge w17 k j (carryStep w17 k j R) (max M (carryStep w17 k j R))
    have hstep : carryStep G k j R = carryStep w17 k j R := by unfold carryStep; rw [G_eq_w17 (by omega)]
    rw [hstep]; exact carryFrom_congr k j _ _ (by omega) hfin

def carryOk (k : Nat) : Bool :=
  let p := carryFrom w17 k (k + 16) 0 0
  decide (p.2 < 4 * k) && decide (p.1 + 2 * bitsI p.2 + 4 ≤ 2 * k)

theorem carryOk_sound (k : Nat) (hk : k < 4096) (h : carryOk k = true) : CarryGap k := by
  simp only [carryOk, Bool.and_eq_true, decide_eq_true_eq] at h
  unfold CarryGap; rw [carryFrom_congr k (k + 16) 0 0 (Int.le_refl 0) (by omega)]; exact h

def carryAll (lo n : Nat) : Bool := (List.range n).all fun t => carryOk (lo + t)

theorem carryAll_sound (lo n : Nat) (hn : lo + n ≤ 4096) (h : carryAll lo n = true) :
    ∀ k, lo ≤ k → k < lo + n → CarryGap k := by
  intro k h1 h2; simp only [carryAll, List.all_eq_true, List.mem_range] at h
  have := h (k - lo) (by omega); rw [show lo + (k - lo) = k by omega] at this
  exact carryOk_sound k (by omega) this

/-! ## Finite check `early` -/

def EarlyExit (i : Nat) (v : Int) : Prop :=
  ∃ n, i + n ≤ 109 ∧ (∀ j, j < n → 0 ≤ diagRun i j v ∧ diagRun i j v < i + j) ∧
    ((-6 ≤ diagRun i n v ∧ diagRun i n v < 0) ∨ ((i + n : Nat) ≤ diagRun i n v ∧ i + n < 56))

def earlyLoop : Nat → Nat → Int → Bool
  | 0, _, _ => false
  | f + 1, t, v =>
    if 0 ≤ v ∧ v < t then decide (t < 109) && earlyLoop f (t + 1) (diagStep t v)
    else decide (t ≤ 109) && decide ((-6 ≤ v ∧ v < 0) ∨ ((t : Int) ≤ v ∧ t < 56))

theorem earlyLoop_sound : ∀ f t v, earlyLoop f t v = true → EarlyExit t v
  | 0, _, _, h => by simp [earlyLoop] at h
  | f + 1, t, v, h => by
    simp only [earlyLoop] at h; split at h
    · rename_i hin; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨n, hn, hpre, hex⟩ := earlyLoop_sound f _ _ h.2
      refine ⟨n + 1, by omega, fun j hj => ?_, ?_⟩
      · cases j with
        | zero => simp only [diagRun]; omega
        | succ j => simp only [diagRun]; have := hpre j (by omega); exact ⟨this.1, by omega⟩
      · simp only [diagRun]; rw [show t + (n + 1) = t + 1 + n by omega]; exact hex
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨0, by omega, fun _ hj => absurd hj (Nat.not_lt_zero _), by simpa [diagRun] using h.2⟩

def earlyOk : Bool :=
  (List.range 6).all fun a => (List.range (a + 1)).all fun x => earlyLoop 120 (a + 1) x

theorem earlyOk_sound (h : earlyOk = true) :
    ∀ i (x : Nat), 1 ≤ i → i ≤ 6 → x < i → EarlyExit i x := by
  intro i x h1 h6 hx; simp only [earlyOk, List.all_eq_true, List.mem_range] at h
  have := h (i - 1) (by omega) x (by omega); rw [show i - 1 + 1 = i by omega] at this
  exact earlyLoop_sound _ _ _ this

/-! ## Inverse table (excluding the exceptional state `(64, 60)` at `k = 6`) -/

def predSet : Nat → List Int
  | 64 => [60] | 63 => [64] | 62 => [66] | 61 => [67, 68]
  | 60 => [67, 68] | 59 => [69] | 58 => [69] | 57 => [69] | _ => []

def invOk : Bool :=
  (List.range 8).all fun a => (List.range 128).all fun x =>
    decide (diagStep (56 + a) x ∈ predSet (56 + a + 1)) == decide ((x : Int) ∈ predSet (56 + a))

theorem invOk_sound (h : invOk = true) : ∀ t (x : Nat), 56 ≤ t → t < 64 → x < 128 →
    (diagStep t x ∈ predSet (t + 1) ↔ (x : Int) ∈ predSet t) := by
  intro t x h1 h2 hx; simp only [invOk, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  have := h (t - 56) (by omega) x hx; rw [show 56 + (t - 56) = t by omega] at this
  simpa only [decide_eq_decide] using this

/-! ## Finite check `cap` (Lemma 5, `k = 16, 17`) -/

def capStep (g : Nat → Nat) (k M j : Nat) (z : Int) : Int :=
  let u := (if z < 0 then (k : Int) - 1 else max ((k : Int) - 1) (1 + (g z.toNat : Int))) - s2 j
  if j + 1 = M then u else min u j

def capGo (g : Nat → Nat) (k M : Nat) : Nat → Nat → Int → Int
  | 0, _, z => z
  | n + 1, j, z => capGo g k M n (j + 1) (capStep g k M j z)

def CapLeaf (k : Nat) : Prop := 4 * capGo G k (2 ^ k) (2 ^ k) 0 (-1) ≤ 3 * ((2 ^ k : Nat) : Int)

theorem capGo_congr (k M : Nat) (hM : M ≤ 2 ^ 17) : ∀ (n j : Nat) (z : Int), z ≤ (j : Int) → j + n ≤ M →
    capGo G k M n j z = capGo w17 k M n j z
  | 0, _, _, _, _ => rfl
  | n + 1, j, z, hz, hjn => by
    simp only [capGo]
    have hs : capStep G k M j z = capStep w17 k M j z := by
      unfold capStep; by_cases h0 : z < 0
      · simp only [if_pos h0]
      · simp only [if_neg h0]; rw [G_eq_w17 (by omega)]
    rw [hs]
    by_cases hlast : j + 1 = M
    · have : n = 0 := by omega
      subst this; rfl
    · apply capGo_congr k M hM n _ _ _ (by omega); unfold capStep; simp only [if_neg hlast]; omega

def capOk (k : Nat) : Bool :=
  decide (4 * capGo w17 k (2 ^ k) (2 ^ k) 0 (-1) ≤ 3 * ((2 ^ k : Nat) : Int))

theorem capOk_sound (k : Nat) (hk : k ≤ 17) (h : capOk k = true) : CapLeaf k := by
  simp only [capOk, decide_eq_true_eq] at h; unfold CapLeaf
  rw [capGo_congr k (2 ^ k) (pow2_mono hk) _ 0 (-1 : Int) (by omega) (by omega)]; exact h

/-! ## Prefix translation and `cliff` checkpoint -/

theorem diagStep_shift (Q k i v : Nat) (hi : i < 2 ^ (k + 1)) (hv : v < 2 ^ (k + 1)) :
    diagStep (Q * 2 ^ (k + 1) + i) ((Q * 2 ^ (k + 1) + v : Nat) : Int) =
      ((Q * 2 ^ (k + 1) : Nat) : Int) + diagStep i v := by
  unfold diagStep; rw [Int.toNat_ofNat, Int.toNat_ofNat, s2_prefix Q (k + 1) v hv, s2_prefix Q (k + 1) i hi]; omega

theorem diagRun_shift (Q k : Nat) : ∀ n i (v : Int),
    (∀ t, t < n → 0 ≤ diagRun i t v ∧ diagRun i t v < ((2 ^ (k + 1) : Nat) : Int) ∧ i + t < 2 ^ (k + 1)) →
    diagRun (Q * 2 ^ (k + 1) + i) n (((Q * 2 ^ (k + 1) : Nat) : Int) + v) =
      ((Q * 2 ^ (k + 1) : Nat) : Int) + diagRun i n v
  | 0, _, _, _ => rfl
  | n + 1, i, v, h => by
    obtain ⟨h0, h1, h2⟩ := h 0 (by omega)
    simp only [diagRun, Nat.add_zero] at h0 h1 h2 ⊢
    rw [show ((Q * 2 ^ (k + 1) : Nat) : Int) + v = ((Q * 2 ^ (k + 1) + v.toNat : Nat) : Int) by omega,
        diagStep_shift Q k i v.toNat h2 (by omega), show (v.toNat : Int) = v by omega,
        show Q * 2 ^ (k + 1) + i + 1 = Q * 2 ^ (k + 1) + (i + 1) by omega]
    apply diagRun_shift Q k n; intro t ht; have := h (t + 1) (by omega)
    simp only [diagRun] at this; exact ⟨this.1, this.2.1, by omega⟩

theorem cliff_checkpoint (Q k u z : Nat) (hu1 : 1 ≤ u) (hu : u ≤ 2 ^ k) (hz : z < 2 ^ k)
    (hc : k ≤ u + 1 ∨ k ≤ z + 2) :
    ((frameC Q k - u + 1 : Nat) : Int) ≤ diagStep (frameC Q k - u) ((frameC Q k + z : Nat) : Int) := by
  have := diag_cliff Q k u z hu1 hu hz; have : u ≤ frameC Q k := by unfold frameC; omega
  omega

/-! ## Finite check `short` (Lemma 4, `k < 32`) -/

def ShortPass (k C : Nat) (exc : Prop) (i : Nat) (v : Int) : Prop :=
  ∃ n, (∀ t, t < n → 0 ≤ diagRun i t v ∧ diagRun i t v < ((2 * C : Nat) : Int) ∧ i + t < 2 * C ∧
      diagRun i t v < ((i + t : Nat) : Int) ∧ ((i + t : Nat) : Int) - diagRun i t v ≤ 36 ∧
      i + t < C + 5) ∧
    ((((i + n : Nat) : Int) ≤ diagRun i n v ∧ 0 ≤ diagRun i n v ∧ diagRun i n v < ((2 * C : Nat) : Int)) ∨
      (exc ∧ k = 6 ∧ i + n = 64 ∧ diagRun i n v = 60))

def shortLoop (k C : Nat) (exc : Bool) : Nat → Nat → Int → Bool
  | 0, _, _ => false
  | f + 1, i, v =>
    if (i : Int) ≤ v then decide (0 ≤ v ∧ v < ((2 * C : Nat) : Int))
    else decide (0 ≤ v ∧ v < ((2 * C : Nat) : Int) ∧ i < 2 * C ∧ (i : Int) - v ≤ 36) &&
      (if k = 6 ∧ i = 64 ∧ v = 60 then exc
       else decide (i < C + 5) && shortLoop k C exc f (i + 1) (diagStep i v))

theorem shortLoop_sound (k C : Nat) (exc : Bool) :
    ∀ f i v, shortLoop k C exc f i v = true → ShortPass k C (exc = true) i v
  | 0, _, _, h => by simp [shortLoop] at h
  | f + 1, i, v, h => by
    simp only [shortLoop] at h; split at h
    · rename_i hiv; simp only [decide_eq_true_eq] at h
      exact ⟨0, fun _ ht => absurd ht (Nat.not_lt_zero _), Or.inl ⟨by simpa using hiv, h⟩⟩
    · rename_i hiv; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hr, hrest⟩ := h; split at hrest
      · rename_i hexc
        exact ⟨0, fun _ ht => absurd ht (Nat.not_lt_zero _),
          Or.inr ⟨hrest, hexc.1, by simpa using hexc.2.1, by simpa [diagRun] using hexc.2.2⟩⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest
        obtain ⟨n, hpre, hfin⟩ := shortLoop_sound k C exc f _ _ hrest.2
        refine ⟨n + 1, fun t ht => ?_, ?_⟩
        · cases t with
          | zero => simp only [diagRun, Nat.add_zero]; omega
          | succ t =>
            have := hpre t (by omega); simp only [diagRun]
            rw [show i + (t + 1) = i + 1 + t by omega]; exact this
        · simp only [diagRun]; rw [show i + (n + 1) = i + 1 + n by omega]; exact hfin

def shortOk : Bool :=
  (List.range 31).all fun a =>
    (List.range (min (a + 1) (2 ^ (a + 1)))).all fun b =>
      (List.range (min (a + 2) (2 ^ (a + 1)))).all fun z =>
        if ((2 ^ (a + 1) - (b + 1) + 1 : Nat) : Int) ≤
            diagStep (2 ^ (a + 1) - (b + 1)) ((2 ^ (a + 1) + z : Nat) : Int) then true
        else decide (3 ≤ a + 1) &&
          shortLoop (a + 1) (2 ^ (a + 1)) (a + 1 == 6 && b + 1 == 1 && z == 0) 60
            (2 ^ (a + 1) - (b + 1) + 1)
            (diagStep (2 ^ (a + 1) - (b + 1)) ((2 ^ (a + 1) + z : Nat) : Int))

theorem shortOk_sound (h : shortOk = true) : ∀ k u z, 1 ≤ k → k ≤ 31 → 1 ≤ u → u ≤ k →
    u ≤ 2 ^ k → z ≤ k → z < 2 ^ k →
    ((2 ^ k - u + 1 : Nat) : Int) ≤ diagStep (2 ^ k - u) ((2 ^ k + z : Nat) : Int) ∨
    (3 ≤ k ∧ ShortPass k (2 ^ k) (k = 6 ∧ u = 1 ∧ z = 0) (2 ^ k - u + 1)
      (diagStep (2 ^ k - u) ((2 ^ k + z : Nat) : Int))) := by
  intro k u z hk1 hk hu1 huk hu hzk hz
  simp only [shortOk, List.all_eq_true, List.mem_range] at h
  have := h (k - 1) (by omega) (u - 1) (by rw [show k - 1 + 1 = k by omega]; omega) z
    (by rw [show k - 1 + 1 = k by omega]; omega)
  rw [show k - 1 + 1 = k by omega, show u - 1 + 1 = u by omega] at this
  split at this
  · exact Or.inl ‹_›
  · right; simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    have hs := shortLoop_sound _ _ _ _ _ _ this.2
    rw [show ((k == 6 && u == 1 && z == 0) = true) = (k = 6 ∧ u = 1 ∧ z = 0) by
      simp [Bool.and_eq_true, beq_iff_eq, and_assoc]] at hs
    exact ⟨this.1, hs⟩

end Cand
end DR

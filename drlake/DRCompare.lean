/-
  A096303 proof candidate, Section 2: the two monotone comparisons.

  `G x = max_{u ≤ x} F(u)`, the pivot identity (eq. `pivot`), the reverse process (eq. `rev`)
  with its word structure, and the soundness of the fixed-point tables of Lemma 2.
  The module is precompiled so that the table checks in `DRTables` run as native code.
-/
import DRCore

namespace DR
namespace Cand

/-! ## The cumulative maximum `G` -/

/-- `G x = max_{u ≤ x} F u`, the cumulative maximum of `F = step`. -/
def G : Nat → Nat
  | 0 => step 0
  | n + 1 => max (G n) (step (n + 1))

theorem step_le_G {u x : Nat} (h : u ≤ x) : step u ≤ G x := by
  induction x with
  | zero =>
    have : u = 0 := by omega
    subst this; simp [G]
  | succ x ih =>
    simp only [G]
    by_cases hu : u = x + 1
    · subst hu; omega
    · have := ih (by omega); omega

theorem G_le {x M : Nat} (h : ∀ u, u ≤ x → step u ≤ M) : G x ≤ M := by
  induction x with
  | zero => simp only [G]; exact h 0 (Nat.le_refl 0)
  | succ x ih =>
    simp only [G]
    have := ih (fun u hu => h u (by omega))
    have := h (x + 1) (Nat.le_refl _)
    omega

theorem G_attained (x : Nat) : ∃ u, u ≤ x ∧ G x = step u := by
  induction x with
  | zero => exact ⟨0, Nat.le_refl 0, rfl⟩
  | succ x ih =>
    obtain ⟨u, hu, he⟩ := ih
    simp only [G]
    by_cases hc : step (x + 1) ≤ G x
    · exact ⟨u, by omega, by omega⟩
    · exact ⟨x + 1, Nat.le_refl _, by omega⟩

theorem G_mono {x y : Nat} (h : x ≤ y) : G x ≤ G y :=
  G_le fun _ hu => step_le_G (by omega)

theorem le_G (x : Nat) : x ≤ G x := by
  have := step_le_G (Nat.le_refl x); unfold step at this; omega

/-- **Eq. `pivot`.** For `P = Q·2^a`, `Q ≥ 1`, `0 ≤ z < 2^a`:
    `G(P + z) = max(G(P − 1), P + s(P) + G(z))`. -/
theorem pivot (Q a z : Nat) (hQ : 1 ≤ Q) (hz : z < 2 ^ a) :
    G (Q * 2 ^ a + z) = max (G (Q * 2 ^ a - 1)) (Q * 2 ^ a + s2 (Q * 2 ^ a) + G z) := by
  have hpa := Nat.two_pow_pos a
  have hP : 1 ≤ Q * 2 ^ a := Nat.mul_le_mul hQ hpa
  have hsP : s2 (Q * 2 ^ a) = s2 Q := by
    have := s2_prefix Q a 0 hpa; rw [Nat.add_zero, s2_zero, Nat.add_zero] at this; exact this
  have hstep : ∀ w, w < 2 ^ a → step (Q * 2 ^ a + w) = Q * 2 ^ a + s2 (Q * 2 ^ a) + step w := by
    intro w hw
    unfold step; rw [s2_prefix Q a w hw, hsP]; omega
  apply Nat.le_antisymm
  · apply G_le
    intro u hu
    by_cases hlow : u < Q * 2 ^ a
    · have := step_le_G (show u ≤ Q * 2 ^ a - 1 by omega); omega
    · have e : u = Q * 2 ^ a + (u - Q * 2 ^ a) := by omega
      rw [e, hstep _ (by omega)]
      have := step_le_G (show u - Q * 2 ^ a ≤ z by omega); omega
  · have h1 := G_mono (show Q * 2 ^ a - 1 ≤ Q * 2 ^ a + z by omega)
    obtain ⟨w, hw, he⟩ := G_attained z
    have h2 := step_le_G (show Q * 2 ^ a + w ≤ Q * 2 ^ a + z by omega)
    rw [hstep w (by omega)] at h2
    rw [he]; omega

/-! ## The reverse process (eq. `rev`) -/

/-- One update of eq. `rev`: `Y ← max(H, G(Y) + b − s(i))`. -/
def revStep (b : Int) (H i Y : Nat) : Nat :=
  (max (H : Int) ((G Y : Int) + b - (s2 i : Int))).toNat

theorem revStep_ge (b : Int) (H i Y : Nat) : H ≤ revStep b H i Y := by
  unfold revStep; omega

theorem revStep_mono {b b' : Int} {H i Y Y' : Nat} (hb : b ≤ b') (hY : Y ≤ Y') :
    revStep b H i Y ≤ revStep b' H i Y' := by
  have := G_mono hY
  unfold revStep; omega

/-- The top bit of the clock shifts the coefficient. -/
theorem revStep_shift (b : Int) (H n j Y : Nat) (hj : j < 2 ^ n) :
    revStep b H (2 ^ n + j) Y = revStep (b - 1) H j Y := by
  unfold revStep; rw [s2_add_pow n j hj]; congr 1; omega

/-- `runW b H n k Y`: the first `k` updates `i = 2^n − 1, 2^n − 2, …` of the
    depth-`n` word, started at `Y`. -/
def runW (b : Int) (H n : Nat) : Nat → Nat → Nat
  | 0, Y => Y
  | k + 1, Y => revStep b H (2 ^ n - 1 - k) (runW b H n k Y)

theorem runW_ge (b : Int) (H n : Nat) : ∀ k Y, H ≤ Y → H ≤ runW b H n k Y := by
  intro k
  induction k with
  | zero => intro Y h; exact h
  | succ k _ => intro Y _; exact revStep_ge _ _ _ _

theorem runW_mono {b b' : Int} (H n : Nat) (hb : b ≤ b') :
    ∀ k {Y Y'}, Y ≤ Y' → runW b H n k Y ≤ runW b' H n k Y' := by
  intro k
  induction k with
  | zero => intro Y Y' h; exact h
  | succ k ih => intro Y Y' h; exact revStep_mono hb (ih h)

/-- The first half of the depth-`(n+1)` word is the depth-`n` word at coefficient `b − 1`. -/
theorem runW_first (b : Int) (H n : Nat) :
    ∀ k Y, k ≤ 2 ^ n → runW b H (n + 1) k Y = runW (b - 1) H n k Y := by
  intro k
  induction k with
  | zero => intro Y _; rfl
  | succ k ih =>
    intro Y hk
    simp only [runW]
    rw [ih Y (by omega)]
    have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
    rw [show 2 ^ (n + 1) - 1 - k = 2 ^ n + (2 ^ n - 1 - k) by omega,
      revStep_shift b H n _ _ (by omega)]

/-- The second half of the depth-`(n+1)` word is the depth-`n` word at coefficient `b`. -/
theorem runW_second (b : Int) (H n : Nat) :
    ∀ k Y, k ≤ 2 ^ n →
      runW b H (n + 1) (2 ^ n + k) Y = runW b H n k (runW (b - 1) H n (2 ^ n) Y) := by
  intro k
  induction k with
  | zero => intro Y _; exact runW_first b H n (2 ^ n) Y (Nat.le_refl _)
  | succ k ih =>
    intro Y hk
    have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
    rw [← Nat.add_assoc]
    simp only [runW]
    rw [ih Y (by omega), show 2 ^ (n + 1) - 1 - (2 ^ n + k) = 2 ^ n - 1 - k by omega]

/-- `R_b(H) ≤ M`: every intermediate and final value, over every depth `n`, started at `H`. -/
def RevBound (b : Int) (H M : Nat) : Prop :=
  ∀ n k, k ≤ 2 ^ n → runW b H n k H ≤ M

/-! ## Soundness of the fixed-point tables (Lemma 2, table part)

  States `H … N` and an absorbing overflow state `N + 1`. Row `j ≤ m` of the depth-`d`
  table bounds the depth-`d` word at coefficient `b − j`; the next depth composes rows
  `j` and `min(j + 1, m)` (truncating the coefficient index only weakens the bound). -/

section Tables

variable (b : Int) (H N m : Nat) (tab : Nat → Nat → Nat → Nat)

/-- The axioms a concrete table iteration must satisfy. -/
structure TableSpec : Prop where
  base : ∀ j Y, j ≤ m → H ≤ Y → Y ≤ N → tab 0 j Y = min (N + 1) (revStep (b - j) H 0 Y)
  base_le : ∀ j Y, j ≤ m → Y ≤ N + 1 → tab 0 j Y ≤ N + 1
  base_top : ∀ j, j ≤ m → tab 0 j (N + 1) = N + 1
  step : ∀ d j Y, j ≤ m → Y ≤ N + 1 → tab (d + 1) j Y = tab d j (tab d (min (j + 1) m) Y)

variable {b H N m tab}

theorem TableSpec.top (hs : TableSpec b H N m tab) :
    ∀ d j, j ≤ m → tab d j (N + 1) = N + 1 := by
  intro d
  induction d with
  | zero => exact hs.base_top
  | succ d ih =>
    intro j hj
    rw [hs.step d j (N + 1) hj (Nat.le_refl _), ih _ (by omega), ih j hj]

theorem TableSpec.le (hs : TableSpec b H N m tab) :
    ∀ d j Y, j ≤ m → Y ≤ N + 1 → tab d j Y ≤ N + 1 := by
  intro d
  induction d with
  | zero => exact hs.base_le
  | succ d ih =>
    intro j Y hj hY
    rw [hs.step d j Y hj hY]
    exact ih j _ hj (ih _ Y (by omega) hY)

/-- **Table soundness.** A table entry `≤ N` bounds every prefix of the true word by `N`
    and its final value by the entry. -/
theorem TableSpec.sound (hs : TableSpec b H N m tab) :
    ∀ d j Y, j ≤ m → H ≤ Y → Y ≤ N → tab d j Y ≤ N →
      (∀ k, k ≤ 2 ^ d → runW (b - j) H d k Y ≤ N) ∧ runW (b - j) H d (2 ^ d) Y ≤ tab d j Y := by
  intro d
  induction d with
  | zero =>
    intro j Y hj hHY hYN hT
    rw [hs.base j Y hj hHY hYN] at hT ⊢
    have h1 : runW (b - j) H 0 1 Y = revStep (b - j) H 0 Y := rfl
    refine ⟨fun k hk => ?_, ?_⟩
    · rcases (show k = 0 ∨ k = 1 by simp at hk; omega) with rfl | rfl
      · exact hYN
      · rw [h1]; omega
    · simp only [Nat.pow_zero]; rw [h1]; omega
  | succ d ih =>
    intro j Y hj hHY hYN hT
    have hj' : min (j + 1) m ≤ m := Nat.min_le_right _ _
    have hYN1 : Y ≤ N + 1 := by omega
    rw [hs.step d j Y hj hYN1] at hT ⊢
    -- the intermediate entry
    have hZle := hs.le d (min (j + 1) m) Y hj' hYN1
    have hZ : tab d (min (j + 1) m) Y ≤ N := by
      rcases Nat.lt_or_ge N (tab d (min (j + 1) m) Y) with h | h
      · have e : tab d (min (j + 1) m) Y = N + 1 := by omega
        rw [e, hs.top d j hj] at hT; omega
      · exact h
    obtain ⟨p1, f1⟩ := ih _ Y hj' hHY hYN hZ
    have hcoef : b - (j : Int) - 1 ≤ b - ((min (j + 1) m : Nat) : Int) := by omega
    -- first half, at coefficient b − j − 1
    have hfirst : ∀ k, k ≤ 2 ^ d →
        runW (b - j - 1) H d k Y ≤ runW (b - ((min (j + 1) m : Nat) : Int)) H d k Y :=
      fun k _ => runW_mono H d hcoef k (Nat.le_refl Y)
    have hY1 := hfirst (2 ^ d) (Nat.le_refl _)
    have hHY1 := runW_ge (b - j - 1) H d (2 ^ d) Y hHY
    obtain ⟨p2, f2⟩ := ih j _ hj (by omega) hZ hT
    have hsecond : ∀ k, runW (b - j) H d k (runW (b - j - 1) H d (2 ^ d) Y) ≤
        runW (b - j) H d k (tab d (min (j + 1) m) Y) :=
      fun k => runW_mono H d (Int.le_refl _) k (by omega)
    have hp : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
    refine ⟨fun k hk => ?_, ?_⟩
    · rcases Nat.lt_or_ge (2 ^ d) k with hk2 | hk2
      · have e : k = 2 ^ d + (k - 2 ^ d) := by omega
        rw [e, runW_second (b - j) H d _ Y (by omega)]
        exact Nat.le_trans (hsecond _) (p2 _ (by omega))
      · rw [runW_first (b - j) H d k Y hk2]
        exact Nat.le_trans (hfirst k hk2) (p1 k hk2)
    · rw [hp, runW_second (b - j) H d _ Y (Nat.le_refl _)]
      exact Nat.le_trans (hsecond _) f2

/-- Floors that never overflow, at every depth, give `R_b(H) ≤ N`. -/
theorem TableSpec.revBound (hs : TableSpec b H N m tab) (hHN : H ≤ N)
    (hfloor : ∀ d, tab d 0 H ≤ N) : RevBound b H N := by
  intro n k hk
  have := (hs.sound n 0 H (Nat.zero_le _) (Nat.le_refl _) hHN (hfloor n)).1 k hk
  simpa using this

end Tables

/-! ## Concrete tables -/

/-- `max_{x−j ≤ u ≤ x} F u` (with truncated subtraction). -/
def wmax (x : Nat) : Nat → Nat
  | 0 => step x
  | j + 1 => max (wmax x j) (step (x - (j + 1)))

theorem wmax_le_G (x : Nat) : ∀ j, wmax x j ≤ G x := by
  intro j
  induction j with
  | zero => exact step_le_G (Nat.le_refl x)
  | succ j ih => simp only [wmax]; have := step_le_G (show x - (j + 1) ≤ x by omega); omega

theorem le_wmax (x : Nat) : ∀ j u, x - j ≤ u → u ≤ x → step u ≤ wmax x j := by
  intro j
  induction j with
  | zero => intro u h1 h2; rw [show u = x by omega]; exact Nat.le_refl _
  | succ j ih =>
    intro u h1 h2
    simp only [wmax]
    by_cases hu : x - j ≤ u
    · have := ih u hu h2; omega
    · rw [show u = x - (j + 1) by omega]; omega

/-- Below `2^W` only the last `W + 1` arguments matter for `G`. -/
theorem G_eq_wmax (W x : Nat) (hx : x < 2 ^ W) : G x = wmax x W := by
  apply Nat.le_antisymm _ (wmax_le_G x W)
  apply G_le
  intro u hu
  by_cases h : x - W ≤ u
  · exact le_wmax x W u h hu
  · have hs := s2_le_of_lt_pow W u (by omega)
    have := le_wmax x W x (by omega) (Nat.le_refl x)
    unfold step at *; omega

/-- Entry `Y` of row `j` of table `t`, with default `N + 1` (the overflow state). -/
def look (N : Nat) (t : Array (Array Nat)) (j Y : Nat) : Nat :=
  (t.getD j #[]).getD Y (N + 1)

theorem look_ofFn (N m : Nat) (f : Fin (m + 1) → Fin (N + 2) → Nat) (j Y : Nat)
    (hj : j ≤ m) (hY : Y ≤ N + 1) :
    look N (Array.ofFn fun j => Array.ofFn (f j)) j Y = f ⟨j, by omega⟩ ⟨Y, by omega⟩ := by
  unfold look Array.getD
  simp [Array.size_ofFn, Array.getElem_ofFn, show j < m + 1 by omega, show Y < N + 2 by omega]

/-- Depth-zero rows: row `j` is one update at coefficient `b − j`, capped at `N + 1`. -/
def row0 (b : Int) (H N m : Nat) : Array (Array Nat) :=
  Array.ofFn (n := m + 1) fun j => Array.ofFn (n := N + 2) fun Y =>
    if Y.val ≤ N then
      min (N + 1) (max (H : Int) ((wmax Y.val 17 : Int) + (b - (j.val : Int)))).toNat
    else N + 1

/-- One depth: row `j` becomes row `j` after row `min(j + 1, m)`. -/
def tabNext (N m : Nat) (t : Array (Array Nat)) : Array (Array Nat) :=
  Array.ofFn (n := m + 1) fun j => Array.ofFn (n := N + 2) fun Y =>
    look N t j.val (look N t (min (j.val + 1) m) Y.val)

def tabA (b : Int) (H N m : Nat) : Nat → Array (Array Nat)
  | 0 => row0 b H N m
  | d + 1 => tabNext N m (tabA b H N m d)

theorem tabA_spec (b : Int) (H N m : Nat) (hN : N + 1 < 2 ^ 17) :
    TableSpec b H N m (fun d j Y => look N (tabA b H N m d) j Y) where
  base := by
    intro j Y hj _ hYN
    simp only [tabA, row0]
    rw [look_ofFn N m _ j Y hj (by omega)]
    simp only [if_pos hYN]
    rw [← G_eq_wmax 17 Y (by omega)]
    unfold revStep
    rw [s2_zero]
    congr 2
    omega
  base_le := by
    intro j Y hj hY
    simp only [tabA, row0]
    rw [look_ofFn N m _ j Y hj hY]
    split <;> omega
  base_top := by
    intro j hj
    simp only [tabA, row0]
    rw [look_ofFn N m _ j (N + 1) hj (Nat.le_refl _)]
    simp only [if_neg (show ¬ N + 1 ≤ N by omega)]
  step := by
    intro d j Y hj hY
    simp only [tabA, tabNext]
    rw [look_ofFn N m _ j Y hj hY]

/-- The finite check of `reverse` in `verify.py`: the table is fixed at depth `d0`, and the
    floor input never overflows through depth `d0`. -/
def checkRev (b : Int) (H N m d0 : Nat) : Bool :=
  decide (tabNext N m (tabA b H N m d0) = tabA b H N m d0) &&
    (List.range (d0 + 1)).all fun d => decide (look N (tabA b H N m d) 0 H ≤ N)

theorem checkRev_sound (b : Int) (H N m d0 : Nat) (hN : N + 1 < 2 ^ 17) (hHN : H ≤ N)
    (hc : checkRev b H N m d0 = true) : RevBound b H N := by
  simp only [checkRev, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hc
  obtain ⟨hfix, hfl⟩ := hc
  have hstab : ∀ e, tabA b H N m (d0 + e) = tabA b H N m d0 := by
    intro e
    induction e with
    | zero => rfl
    | succ e ih => rw [← Nat.add_assoc]; simp only [tabA]; rw [ih, hfix]
  apply (tabA_spec b H N m hN).revBound hHN
  intro d
  rcases Nat.lt_or_ge d0 d with h | h
  · have e : d = d0 + (d - d0) := by omega
    show look N (tabA b H N m d) 0 H ≤ N
    rw [e, hstab]
    have := hfl d0 (by omega)
    simpa using this
  · have := hfl d (by omega)
    simpa using this

end Cand
end DR

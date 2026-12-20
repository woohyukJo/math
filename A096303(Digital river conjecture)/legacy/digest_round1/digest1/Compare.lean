/-
  Digest 1 — Monotone comparison processes (Section 2, Lemmas 2 & 3).
  Unifies `revStep` and `fstep` into a single `cmpStep` operator.
-/
import Core

namespace DR
namespace Cand

/-! ## Unified monotone update `max(H, G(Y) + b − s₂(i))` -/

def cmpStep (b : Int) (H i Y : Nat) : Nat :=
  (max (H : Int) ((G Y : Int) + b - (s2 i : Int))).toNat

theorem cmpStep_ge (b : Int) (H i Y : Nat) : H ≤ cmpStep b H i Y := by unfold cmpStep; omega

theorem cmpStep_mono {b b' : Int} {H H' i Y Y' : Nat} (hb : b ≤ b') (hH : H ≤ H') (hY : Y ≤ Y') :
    cmpStep b H i Y ≤ cmpStep b' H' i Y' := by have := G_mono hY; unfold cmpStep; omega

theorem cmpStep_shift (b : Int) (H n j Y : Nat) (hj : j < 2 ^ n) :
    cmpStep b H (2 ^ n + j) Y = cmpStep (b - 1) H j Y := by
  unfold cmpStep; rw [s2_add_pow n j hj]; congr 1; omega

/-! ## Reverse process `runW` (Lemma 2) -/

/-- First `k` updates `i = 2^n − 1, 2^n − 2, …` started at `Y`. -/
def runW (b : Int) (H n : Nat) : Nat → Nat → Nat
  | 0, Y => Y
  | k + 1, Y => cmpStep b H (2 ^ n - 1 - k) (runW b H n k Y)

theorem runW_ge (b : Int) (H n : Nat) : ∀ k Y, H ≤ Y → H ≤ runW b H n k Y
  | 0, _, h => h
  | _ + 1, _, _ => cmpStep_ge ..

theorem runW_mono {b b' : Int} {H H' : Nat} (n : Nat) (hb : b ≤ b') (hH : H ≤ H') :
    ∀ k {Y Y'}, Y ≤ Y' → runW b H n k Y ≤ runW b' H' n k Y'
  | 0, _, _, h => h
  | k + 1, _, _, h => cmpStep_mono hb hH (runW_mono n hb hH k h)

theorem runW_first (b : Int) (H n : Nat) : ∀ k Y, k ≤ 2 ^ n →
    runW b H (n + 1) k Y = runW (b - 1) H n k Y
  | 0, _, _ => rfl
  | k + 1, Y, hk => by
    have := pow2_pred (show 1 ≤ n + 1 by omega)
    simp only [runW, runW_first b H n k Y (by omega)]
    rw [show 2 ^ (n + 1) - 1 - k = 2 ^ n + (2 ^ n - 1 - k) by omega,
        cmpStep_shift b H n _ _ (by omega)]

theorem runW_second (b : Int) (H n : Nat) : ∀ k Y, k ≤ 2 ^ n →
    runW b H (n + 1) (2 ^ n + k) Y = runW b H n k (runW (b - 1) H n (2 ^ n) Y)
  | 0, Y, _ => runW_first b H n (2 ^ n) Y (Nat.le_refl _)
  | k + 1, Y, hk => by
    have := pow2_pred (show 1 ≤ n + 1 by omega)
    rw [← Nat.add_assoc]; simp only [runW, runW_second b H n k Y (by omega)]
    rw [show 2 ^ (n + 1) - 1 - (2 ^ n + k) = 2 ^ n - 1 - k by omega]

theorem runW_cont (b : Int) (H n k0 : Nat) {Y Y' : Nat}
    (h : runW b H n k0 Y = runW b H n k0 Y') : ∀ m, runW b H n (k0 + m) Y = runW b H n (k0 + m) Y'
  | 0 => h
  | m + 1 => by rw [← Nat.add_assoc]; simp only [runW, runW_cont b H n k0 h m]

def RevBound (b : Int) (H M : Nat) : Prop := ∀ n k, k ≤ 2 ^ n → runW b H n k H ≤ M

theorem RevBound.mono {b : Int} {H M M' : Nat} (h : RevBound b H M) (hM : M ≤ M') :
    RevBound b H M' := fun n k hk => Nat.le_trans (h n k hk) hM

theorem RevBound.anti_b {b b' : Int} {H M : Nat} (h : RevBound b' H M) (hb : b ≤ b') :
    RevBound b H M := fun n k hk => Nat.le_trans (runW_mono n hb (Nat.le_refl H) k (Nat.le_refl H)) (h n k hk)

theorem RevBound.floor_mono {b : Int} {H H' M : Nat} (h : RevBound b H' M) (hH : H ≤ H') :
    RevBound b H M := fun n k hk => Nat.le_trans (runW_mono n (Int.le_refl b) hH k hH) (h n k hk)

/-- **Pivot domination.** Excess over `P = 2^a` is bounded by `RevBound b₂ H₂ B`. -/
theorem rev_dominate (a F1 H2 B : Nat) (b1 b2 : Int) (hF : F1 ≤ 2 ^ a + H2)
    (ha : (a : Int) - 1 + b1 ≤ H2) (hb : 1 + b1 ≤ b2)
    (hB : RevBound b2 H2 B) (hBa : B < 2 ^ a) : RevBound b1 F1 (2 ^ a + B) := by
  intro n k hk
  have key : ∀ k, k ≤ 2 ^ n → runW b1 F1 n k F1 ≤ 2 ^ a + runW b2 H2 n k H2 := by
    intro k; induction k with
    | zero => intro _; exact hF
    | succ k ih =>
      intro hk; have hY := ih (by omega); have hX := hB n k (by omega)
      simp only [runW]
      generalize runW b1 F1 n k F1 = Y at hY ⊢
      generalize runW b2 H2 n k H2 = X at hY hX ⊢
      have hGY : G Y ≤ G (1 * 2 ^ a + X) := G_mono (by omega)
      rw [pivot 1 a X (Nat.le_refl 1) (by omega), Nat.one_mul, s2_pow] at hGY
      have := G_pow_sub_one a; unfold cmpStep; omega
  exact Nat.le_trans (key k hk) (by have := hB n k hk; omega)

/-! ## Fixed-point table soundness (Lemma 2, table part) -/

structure TableSpec (b : Int) (H N m : Nat) (tab : Nat → Nat → Nat → Nat) : Prop where
  base : ∀ j Y, j ≤ m → H ≤ Y → Y ≤ N → tab 0 j Y = min (N + 1) (cmpStep (b - j) H 0 Y)
  base_le : ∀ j Y, j ≤ m → Y ≤ N + 1 → tab 0 j Y ≤ N + 1
  base_top : ∀ j, j ≤ m → tab 0 j (N + 1) = N + 1
  step : ∀ d j Y, j ≤ m → Y ≤ N + 1 → tab (d + 1) j Y = tab d j (tab d (min (j + 1) m) Y)

theorem TableSpec.top {b H N m tab} (hs : TableSpec b H N m tab) :
    ∀ d j, j ≤ m → tab d j (N + 1) = N + 1
  | 0, _, hj => hs.base_top _ hj
  | d + 1, j, hj => by
    rw [hs.step d j (N + 1) hj (Nat.le_refl _), hs.top d _ (Nat.min_le_right _ _), hs.top d j hj]

theorem TableSpec.le {b H N m tab} (hs : TableSpec b H N m tab) :
    ∀ d j Y, j ≤ m → Y ≤ N + 1 → tab d j Y ≤ N + 1
  | 0, _, _, hj, hY => hs.base_le _ _ hj hY
  | d + 1, j, Y, hj, hY => by
    rw [hs.step d j Y hj hY]; exact hs.le d j _ hj (hs.le d _ Y (Nat.min_le_right _ _) hY)

theorem TableSpec.sound {b H N m tab} (hs : TableSpec b H N m tab) :
    ∀ d j Y, j ≤ m → H ≤ Y → Y ≤ N → tab d j Y ≤ N →
      (∀ k, k ≤ 2 ^ d → runW (b - j) H d k Y ≤ N) ∧ runW (b - j) H d (2 ^ d) Y ≤ tab d j Y
  | 0, j, Y, hj, hHY, hYN, hT => by
    rw [hs.base j Y hj hHY hYN] at hT ⊢
    have h1 : runW (b - j) H 0 1 Y = cmpStep (b - j) H 0 Y := rfl
    refine ⟨fun k hk => ?_, by simp only [Nat.pow_zero]; rw [h1]; omega⟩
    rcases (show k = 0 ∨ k = 1 by simp at hk; omega) with rfl | rfl
    · exact hYN
    · rw [h1]; omega
  | d + 1, j, Y, hj, hHY, hYN, hT => by
    have hj' : min (j + 1) m ≤ m := Nat.min_le_right _ _
    rw [hs.step d j Y hj (by omega)] at hT ⊢
    have hZle := hs.le d (min (j + 1) m) Y hj' (by omega)
    have hZ : tab d (min (j + 1) m) Y ≤ N := by
      rcases Nat.lt_or_ge N (tab d (min (j + 1) m) Y) with h | h
      · rw [show tab d (min (j + 1) m) Y = N + 1 by omega, hs.top d j hj] at hT; omega
      · exact h
    obtain ⟨p1, f1⟩ := hs.sound d _ Y hj' hHY hYN hZ
    have hfirst : ∀ k, k ≤ 2 ^ d →
        runW (b - j - 1) H d k Y ≤ runW (b - ((min (j + 1) m : Nat) : Int)) H d k Y :=
      fun k _ => runW_mono d (by omega) (Nat.le_refl H) k (Nat.le_refl Y)
    have hY1 := hfirst (2 ^ d) (Nat.le_refl _)
    have hHY1 := runW_ge (b - j - 1) H d (2 ^ d) Y hHY
    obtain ⟨p2, f2⟩ := hs.sound d j _ hj (by omega) hZ hT
    have hsecond : ∀ k, runW (b - j) H d k (runW (b - j - 1) H d (2 ^ d) Y) ≤
        runW (b - j) H d k (tab d (min (j + 1) m) Y) :=
      fun k => runW_mono d (Int.le_refl _) (Nat.le_refl H) k (by omega)
    have hp : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
    refine ⟨fun k hk => ?_, by rw [hp, runW_second (b - j) H d _ Y (Nat.le_refl _)]; exact Nat.le_trans (hsecond _) f2⟩
    rcases Nat.lt_or_ge (2 ^ d) k with hk2 | hk2
    · rw [show k = 2 ^ d + (k - 2 ^ d) by omega, runW_second (b - j) H d _ Y (by omega)]
      exact Nat.le_trans (hsecond _) (p2 _ (by omega))
    · rw [runW_first (b - j) H d k Y hk2]; exact Nat.le_trans (hfirst k hk2) (p1 k hk2)

def look (N : Nat) (t : Array (Array Nat)) (j Y : Nat) : Nat := (t.getD j #[]).getD Y (N + 1)

theorem look_ofFn (N m : Nat) (f : Fin (m + 1) → Fin (N + 2) → Nat) (j Y : Nat)
    (hj : j ≤ m) (hY : Y ≤ N + 1) :
    look N (Array.ofFn fun j => Array.ofFn (f j)) j Y = f ⟨j, by omega⟩ ⟨Y, by omega⟩ := by
  unfold look Array.getD
  simp [Array.size_ofFn, Array.getElem_ofFn, show j < m + 1 by omega, show Y < N + 2 by omega]

def row0 (b : Int) (H N m : Nat) : Array (Array Nat) :=
  Array.ofFn (n := m + 1) fun j => Array.ofFn (n := N + 2) fun Y =>
    if Y.val ≤ N then min (N + 1) (max (H : Int) ((wmax Y.val 17 : Int) + (b - (j.val : Int)))).toNat
    else N + 1

def tabNext (N m : Nat) (t : Array (Array Nat)) : Array (Array Nat) :=
  Array.ofFn (n := m + 1) fun j => Array.ofFn (n := N + 2) fun Y =>
    look N t j.val (look N t (min (j.val + 1) m) Y.val)

def tabA (b : Int) (H N m : Nat) : Nat → Array (Array Nat)
  | 0 => row0 b H N m
  | d + 1 => tabNext N m (tabA b H N m d)

theorem tabA_spec (b : Int) (H N m : Nat) (hN : N + 1 < 2 ^ 17) :
    TableSpec b H N m (fun d j Y => look N (tabA b H N m d) j Y) where
  base j Y hj _ hYN := by
    simp only [tabA, row0]; rw [look_ofFn N m _ j Y hj (by omega), if_pos hYN]
    rw [← G_eq_wmax 17 Y (by omega)]; unfold cmpStep; simp [s2_zero]
  base_le j Y hj hY := by
    simp only [tabA, row0]; rw [look_ofFn N m _ j Y hj hY]; split <;> omega
  base_top j hj := by
    simp only [tabA, row0]; rw [look_ofFn N m _ j (N + 1) hj (Nat.le_refl _)]
    simp [show ¬ N + 1 ≤ N by omega]
  step d j Y hj hY := by simp only [tabA, tabNext]; rw [look_ofFn N m _ j Y hj hY]

def checkRev (b : Int) (H N m d0 : Nat) : Bool :=
  decide (tabNext N m (tabA b H N m d0) = tabA b H N m d0) &&
    (List.range (d0 + 1)).all fun d => decide (look N (tabA b H N m d) 0 H ≤ N)

theorem checkRev_sound (b : Int) (H N m d0 : Nat) (hN : N + 1 < 2 ^ 17) (hHN : H ≤ N)
    (hc : checkRev b H N m d0 = true) : RevBound b H N := by
  simp only [checkRev, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hc
  obtain ⟨hfix, hfl⟩ := hc
  have hstab : ∀ e, tabA b H N m (d0 + e) = tabA b H N m d0 := fun e => by
    induction e with
    | zero => rfl
    | succ e ih => rw [← Nat.add_assoc]; simp only [tabA, ih, hfix]
  intro n k hk
  have hle : look N (tabA b H N m n) 0 H ≤ N := by
    rcases Nat.lt_or_ge d0 n with h | h
    · rw [show n = d0 + (n - d0) by omega, hstab]; simpa using hfl d0 (by omega)
    · simpa using hfl n (by omega)
  simpa using ((tabA_spec b H N m hN).sound n 0 H (Nat.zero_le _) (Nat.le_refl _) hHN hle).1 k hk

/-! ## Forward process `fwdRun` and `ascRun` (Lemma 3) -/

def fwdRun (c : Int) (H : Nat) : Nat → Nat → Nat → Nat
  | _, 0, x => x
  | i0, k + 1, x => fwdRun c H (i0 + 1) k (cmpStep c H i0 x)

def ascRun (H : Nat) : Nat → Nat
  | 0 => H
  | i + 1 => max H (G (ascRun H i) - s2 i)

theorem fwdRun_add (c : Int) (H : Nat) : ∀ k1 i0 k2 x,
    fwdRun c H i0 (k1 + k2) x = fwdRun c H (i0 + k1) k2 (fwdRun c H i0 k1 x)
  | 0, _, _, _ => by simp [fwdRun]
  | k1 + 1, i0, k2, x => by
    rw [Nat.add_right_comm]; simp only [fwdRun, fwdRun_add c H k1 (i0 + 1) k2]
    rw [show i0 + 1 + k1 = i0 + (k1 + 1) by omega]

theorem fwdRun_ge (c : Int) (H : Nat) : ∀ k i0 x, H ≤ x → H ≤ fwdRun c H i0 k x
  | 0, _, _, h => h
  | k + 1, i0, _, _ => fwdRun_ge c H k (i0 + 1) _ (cmpStep_ge ..)

theorem fwdRun_mono {c c' : Int} (H : Nat) (hc : c ≤ c') : ∀ k i0 {x x'}, x ≤ x' →
    fwdRun c H i0 k x ≤ fwdRun c' H i0 k x'
  | 0, _, _, _, h => h
  | k + 1, i0, _, _, h => fwdRun_mono H hc k (i0 + 1) (cmpStep_mono hc (Nat.le_refl H) h)

theorem fwdRun_shift (c : Int) (H j : Nat) : ∀ k i0 x, i0 + k ≤ 2 ^ j →
    fwdRun c H (2 ^ j + i0) k x = fwdRun (c - 1) H i0 k x
  | 0, _, _, _ => rfl
  | k + 1, i0, x, hk => by
    simp only [fwdRun, cmpStep_shift c H j i0 x (by omega)]
    rw [show 2 ^ j + i0 + 1 = 2 ^ j + (i0 + 1) by omega, fwdRun_shift c H j k (i0 + 1) _ (by omega)]

theorem ascRun_eq (H : Nat) : ∀ i, ascRun H i = fwdRun 0 H 0 i H
  | 0 => rfl
  | i + 1 => by
    rw [fwdRun_add 0 H i 0 1, ← ascRun_eq H i]; simp only [ascRun, fwdRun, cmpStep, Nat.zero_add]; omega

def FwdRet (c : Int) (H M j : Nat) : Prop :=
  (∀ k, k ≤ 2 ^ j → fwdRun c H 0 k H ≤ M) ∧ fwdRun c H 0 (2 ^ j) H = H

theorem FwdRet.double {c : Int} {H M j : Nat} (h : FwdRet c H M j) : FwdRet c H M (j + 1) := by
  have hp : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [Nat.pow_succ]; omega
  have hlow_pre : ∀ k, k ≤ 2 ^ j → fwdRun (c - 1) H 0 k H ≤ M :=
    fun k hk => Nat.le_trans (fwdRun_mono H (by omega) k 0 (Nat.le_refl H)) (h.1 k hk)
  have hlow_end : fwdRun (c - 1) H 0 (2 ^ j) H = H :=
    Nat.le_antisymm (Nat.le_trans (fwdRun_mono H (by omega : c - 1 ≤ c) (2 ^ j) 0 (Nat.le_refl H)) (Nat.le_of_eq h.2))
      (fwdRun_ge (c - 1) H _ 0 H (Nat.le_refl H))
  have second : ∀ k, k ≤ 2 ^ j → fwdRun c H 0 (2 ^ j + k) H = fwdRun (c - 1) H 0 k H := fun k hk => by
    rw [fwdRun_add, h.2, Nat.zero_add, ← Nat.add_zero (2 ^ j), fwdRun_shift c H j k 0 H (by omega)]
  refine ⟨fun k hk => ?_, by rw [hp, second _ (Nat.le_refl _)]; exact hlow_end⟩
  rcases Nat.lt_or_ge (2 ^ j) k with h2 | h2
  · rw [show k = 2 ^ j + (k - 2 ^ j) by omega, second _ (by omega)]; exact hlow_pre _ (by omega)
  · exact h.1 k h2

theorem FwdRet.all {H M j : Nat} (h : FwdRet 0 H M j) : ∀ i, ascRun H i ≤ M := by
  have hall : ∀ e, FwdRet 0 H M (j + e) := fun e => by
    induction e with
    | zero => exact h
    | succ e ih => exact ih.double
  intro i; rw [ascRun_eq]
  exact (hall i).1 i (Nat.le_trans (Nat.le_of_lt (lt_two_pow' i)) (pow2_mono (by omega)))

def fwdOk (H M : Nat) : Nat → Nat → Nat → Bool
  | _, 0, x => decide (x ≤ M) && decide (x = H)
  | i0, k + 1, x =>
    decide (x ≤ M) && fwdOk H M (i0 + 1) k (max (H : Int) ((wmax x 64 : Int) - (s2 i0 : Int))).toNat

theorem fwdOk_sound (H M : Nat) (hM : M < 2 ^ 64) : ∀ k i0 x, fwdOk H M i0 k x = true →
    (∀ k', k' ≤ k → fwdRun 0 H i0 k' x ≤ M) ∧ fwdRun 0 H i0 k x = H
  | 0, _, _, hc => by
    simp only [fwdOk, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨fun k' hk => by rw [show k' = 0 by omega]; exact hc.1, hc.2⟩
  | k + 1, i0, x, hc => by
    simp only [fwdOk, Bool.and_eq_true, decide_eq_true_eq] at hc
    rw [← G_eq_wmax 64 x (by omega)] at hc
    obtain ⟨h1, h2⟩ := fwdOk_sound H M hM k (i0 + 1) _ (by simpa [cmpStep] using hc.2)
    exact ⟨fun k' hk => by cases k' with | zero => exact hc.1 | succ k' => exact h1 k' (by omega), h2⟩

theorem fwdOk_ret (H M j : Nat) (hM : M < 2 ^ 64) (hc : fwdOk H M 0 (2 ^ j) H = true) :
    FwdRet 0 H M j := fwdOk_sound H M hM _ 0 H hc

/-! ## Lemma 2, general part (`⌈log₂ H⌉ ≥ 64`) -/

def sumS : Nat → Nat
  | 0 => 0
  | k + 1 => sumS k + s2 k

theorem sumS_shift (l : Nat) : ∀ a, a ≤ 2 ^ l → sumS (2 ^ l + a) = sumS (2 ^ l) + a + sumS a
  | 0, _ => rfl
  | a + 1, ha => by
    rw [← Nat.add_assoc]; simp only [sumS, sumS_shift l a (by omega), s2_add_pow l a (by omega)]; omega

theorem sumS_le : ∀ (l a : Nat), a ≤ 2 ^ l → 2 * sumS a ≤ l * a
  | 0, a, ha => by rcases (show a = 0 ∨ a = 1 by simp at ha; omega) with rfl | rfl <;> simp [sumS, s2_zero]
  | l + 1, a, ha => by
    have hp : 2 ^ (l + 1) = 2 ^ l + 2 ^ l := by rw [Nat.pow_succ]; omega
    rcases Nat.lt_or_ge (2 ^ l) a with h | h
    · obtain ⟨a', rfl⟩ : ∃ a', a = 2 ^ l + a' := ⟨a - 2 ^ l, by omega⟩
      rw [sumS_shift l a' (by omega)]
      have h1 := sumS_le l (2 ^ l) (Nat.le_refl _); have h2 := sumS_le l a' (by omega)
      have e : (l + 1) * (2 ^ l + a') = l * 2 ^ l + l * a' + 2 ^ l + a' := by
        rw [Nat.succ_mul, Nat.mul_add]; omega
      rw [e]; omega
    · have := sumS_le l a h; have := Nat.mul_le_mul_right a (show l ≤ l + 1 by omega); omega

theorem rev_descend (b : Int) (H n l Y : Nat) (hb : b ≤ 2) (hl : 1 ≤ l) (hn : 3 * l + 10 ≤ 2 * n)
    (hHY : H ≤ Y) (hY : Y ≤ 2 ^ l) :
    ∃ k0, k0 ≤ 2 ^ n ∧ runW b H n k0 Y = H ∧ ∀ i, i ≤ k0 → runW b H n i Y ≤ Y := by
  have hln := pow2_mono (show l ≤ n by omega)
  have Q : ∀ k, k ≤ 2 ^ l →
      (∃ j, j ≤ k ∧ runW b H n j Y = H ∧ ∀ i, i ≤ j → runW b H n i Y ≤ Y) ∨
      (runW b H n k Y + k * (n - l - 2) ≤ Y + sumS k ∧ runW b H n k Y + 3 * k ≤ Y ∧
        ∀ i, i ≤ k → runW b H n i Y ≤ Y) := by
    intro k; induction k with
    | zero =>
      intro _; right; exact ⟨by simp [runW, sumS], by simp [runW], fun i hi => by rw [show i = 0 by omega]; exact Nat.le_refl _⟩
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨j, hj, hjH, hjle⟩ | ⟨hcum, h3, hpre⟩
      · exact Or.inl ⟨j, by omega, hjH, hjle⟩
      · have hG := G_le_add' (runW b H n k Y) l (by omega) hl
        have hc := s2_compl n k (by omega)
        have hS := sumS_le l (k + 1) hk
        have hm1 : (k + 1) * (n - l - 2) = k * (n - l - 2) + (n - l - 2) := Nat.succ_mul _ _
        have hm2 := Nat.mul_le_mul_left (k + 1) (show l + 6 ≤ 2 * (n - l - 2) by omega)
        have hm3 : (k + 1) * (2 * (n - l - 2)) = 2 * ((k + 1) * (n - l - 2)) := Nat.mul_left_comm ..
        have hm4 : (k + 1) * (l + 6) = l * (k + 1) + 6 * (k + 1) := by
          rw [Nat.mul_add, Nat.mul_comm (k + 1) l, Nat.mul_comm (k + 1) 6]
        have hstep : runW b H n (k + 1) Y = cmpStep b H (2 ^ n - 1 - k) (runW b H n k Y) := rfl
        unfold cmpStep at hstep; simp only [sumS] at hS ⊢
        generalize runW b H n k Y = U at *
        have ext : ∀ (hVY : runW b H n (k + 1) Y ≤ Y) i, i ≤ k + 1 → runW b H n i Y ≤ Y := fun hVY i hi => by
          rcases Nat.lt_or_ge i (k + 1) with h | h
          · exact hpre i (by omega)
          · rw [show i = k + 1 by omega]; exact hVY
        by_cases hfl : (G U : Int) + b - (s2 (2 ^ n - 1 - k) : Int) ≤ H
        · have hVH : runW b H n (k + 1) Y = H := by rw [hstep]; omega
          exact Or.inl ⟨k + 1, Nat.le_refl _, hVH, ext (by omega)⟩
        · have hVeq : (runW b H n (k + 1) Y : Int) = (G U : Int) + b - (s2 (2 ^ n - 1 - k) : Int) := by
            rw [hstep]; omega
          have hA : runW b H n (k + 1) Y + (k + 1) * (n - l - 2) ≤ Y + (sumS k + s2 k) := by
            clear hstep hfl ext ih hpre; omega
          have hB : runW b H n (k + 1) Y + 3 * (k + 1) ≤ Y := by
            clear hstep hfl ext ih hpre; omega
          exact Or.inr ⟨hA, hB, ext (by omega)⟩
  have h2l : 2 ≤ 2 ^ l := by simpa using pow2_mono hl
  rcases Q ((Y - H) / 3 + 1) (by omega) with ⟨j, hj, hjH, hjle⟩ | ⟨_, h3, _⟩
  · exact ⟨j, by omega, hjH, hjle⟩
  · have := runW_ge b H n ((Y - H) / 3 + 1) Y hHY; omega

theorem rev_depth (b : Int) (H l n0 C : Nat) (hb : b ≤ 2) (hl : 1 ≤ l)
    (hn0 : 3 * l + 10 ≤ 2 * n0) (hprev : RevBound (b - 1) H (2 ^ l)) (hC : 2 ^ l ≤ C)
    (hsmall : ∀ n, n ≤ n0 → ∀ k, k ≤ 2 ^ n → runW b H n k H ≤ C) : RevBound b H C := by
  intro n; induction n with
  | zero => exact hsmall 0 (Nat.zero_le _)
  | succ n ih =>
    by_cases hn : n + 1 ≤ n0
    · exact hsmall (n + 1) hn
    · intro k hk
      have hp : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
      rcases Nat.lt_or_ge (2 ^ n) k with h | h
      · obtain ⟨k', rfl⟩ : ∃ k', k = 2 ^ n + k' := ⟨k - 2 ^ n, by omega⟩
        rw [runW_second b H n k' H (by omega)]
        have hY := hprev n (2 ^ n) (Nat.le_refl _)
        have hHY := runW_ge (b - 1) H n (2 ^ n) H (Nat.le_refl H)
        generalize runW (b - 1) H n (2 ^ n) H = Y at hY hHY ⊢
        obtain ⟨k0, _, hk0H, hk0le⟩ := rev_descend b H n l Y hb hl (by omega) hHY hY
        rcases Nat.lt_or_ge k0 k' with h2 | h2
        · have hlow : runW b H n k0 H = H :=
            Nat.le_antisymm (Nat.le_trans (runW_mono n (Int.le_refl b) (Nat.le_refl H) k0 hHY) (Nat.le_of_eq hk0H))
              (runW_ge b H n k0 H (Nat.le_refl H))
          have := runW_cont b H n k0 (hk0H.trans hlow.symm) (k' - k0)
          rw [show k0 + (k' - k0) = k' by omega] at this
          rw [this]; exact ih k' (by omega)
        · exact Nat.le_trans (hk0le k' h2) (by omega)
      · rw [runW_first b H n k H h]; exact Nat.le_trans (hprev n k h) hC

theorem rev_linear (b : Int) (H n W : Nat) (hb : b ≤ 2) :
    ∀ k, H + (W + 2) * k < 2 ^ W → runW b H n k H ≤ H + (W + 2) * k
  | 0, _ => by simp [runW]
  | k + 1, h => by
    have e : (W + 2) * (k + 1) = (W + 2) * k + (W + 2) := Nat.mul_succ _ _
    have hU := rev_linear b H n W hb k (by omega)
    have hG := G_le_add (runW b H n k H) W (by omega)
    simp only [runW]; unfold cmpStep; omega

theorem rev_floor (b : Int) (H p : Nat) (hp : 1 ≤ p) (hHp : H ≤ 2 ^ p) (hb : b ≤ -(p : Int)) :
    RevBound b H H := fun n k _ => by
  have stay : ∀ k, runW b H n k H = H := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => simp only [runW, ih]; have := G_le_add' H p hHp hp; unfold cmpStep; omega
  rw [stay]; exact Nat.le_refl H

theorem rev_step_exp (b : Int) (H l : Nat) (hb : b ≤ 2) (hl : 64 ≤ l)
    (hHl : H ≤ 2 ^ l) (hprev : RevBound (b - 1) H (2 ^ l)) :
    RevBound b H (2 ^ ((7 * l + 3) / 4)) := by
  let n0 := (3 * l + 11) / 2
  let d := (7 * l + 3) / 4 - n0
  rw [show (7 * l + 3) / 4 = n0 + d by omega]
  have h2d : 2 * n0 + 3 ≤ 2 ^ d := by
    have := lin_le_pow_from 12 98 9 (by decide) (by decide) d (by omega); omega
  have hB0 : (2 * n0 + 3) * 2 ^ n0 ≤ 2 ^ (n0 + d) := by
    rw [Nat.pow_add, Nat.mul_comm (2 ^ n0)]; exact Nat.mul_le_mul_right _ h2d
  have hsplit : (2 * n0 + 3) * 2 ^ n0 = (2 * n0 + 2) * 2 ^ n0 + 2 ^ n0 := Nat.succ_mul _ _
  have hHn0 := pow2_mono (show l ≤ n0 by omega)
  have htop : 2 ^ (n0 + d) < 2 ^ (2 * n0) := by
    have h1 := pow2_mono (show n0 + d + 1 ≤ 2 * n0 by omega)
    have h2 : 2 ^ (n0 + d + 1) = 2 * 2 ^ (n0 + d) := by rw [Nat.pow_succ]; omega
    have := Nat.two_pow_pos (n0 + d); omega
  apply rev_depth b H l n0 _ hb (by omega) (by omega) hprev (pow2_mono (show l ≤ n0 + d by omega))
  intro n hn k hk
  have := Nat.mul_le_mul_left (2 * n0 + 2) (Nat.le_trans hk (pow2_mono hn))
  have := rev_linear b H n (2 * n0) hb k (by omega)
  omega

def eseq (p : Nat) : Nat → Nat
  | 0 => p
  | t + 1 => (7 * eseq p t + 3) / 4

theorem eseq_ge (p : Nat) : ∀ t, p ≤ eseq p t
  | 0 => Nat.le_refl _
  | t + 1 => by simp only [eseq]; have := eseq_ge p t; omega

theorem eseq_bound (p : Nat) : ∀ t, 4 ^ t * (3 * eseq p t + 4) ≤ 7 ^ t * (3 * p + 4)
  | 0 => by simp [eseq]
  | t + 1 => by
    have h1 : 4 * (3 * eseq p (t + 1) + 4) ≤ 7 * (3 * eseq p t + 4) := by simp only [eseq]; omega
    calc 4 ^ (t + 1) * (3 * eseq p (t + 1) + 4)
        = 4 ^ t * (4 * (3 * eseq p (t + 1) + 4)) := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ 4 ^ t * (7 * (3 * eseq p t + 4)) := Nat.mul_le_mul_left _ h1
      _ = 7 * (4 ^ t * (3 * eseq p t + 4)) := Nat.mul_left_comm ..
      _ ≤ 7 * (7 ^ t * (3 * p + 4)) := Nat.mul_le_mul_left _ (eseq_bound p t)
      _ = 7 ^ (t + 1) * (3 * p + 4) := by rw [Nat.pow_succ, Nat.mul_left_comm, Nat.mul_assoc]

theorem pow_final (p : Nat) (hp : 64 ≤ p) : 7 ^ (p + 2) * (3 * p + 4) ≤ 6 * 8 ^ p := by
  obtain ⟨j, rfl⟩ : ∃ j, p = 64 + j := ⟨p - 64, by omega⟩
  clear hp
  induction j with
  | zero => decide
  | succ j ih =>
    calc 7 ^ (64 + (j + 1) + 2) * (3 * (64 + (j + 1)) + 4)
        = 7 ^ (64 + j + 2) * (7 * (3 * (64 + (j + 1)) + 4)) := by
          rw [show 64 + (j + 1) + 2 = (64 + j + 2) + 1 by omega, Nat.pow_succ, Nat.mul_assoc]
      _ ≤ 7 ^ (64 + j + 2) * (8 * (3 * (64 + j) + 4)) := Nat.mul_le_mul_left _ (by omega)
      _ = 8 * (7 ^ (64 + j + 2) * (3 * (64 + j) + 4)) := Nat.mul_left_comm ..
      _ ≤ 8 * (6 * 8 ^ (64 + j)) := Nat.mul_le_mul_left _ ih
      _ = 6 * 8 ^ (64 + (j + 1)) := by
          rw [show 64 + (j + 1) = (64 + j) + 1 by omega, Nat.pow_succ, Nat.mul_left_comm,
              Nat.mul_comm (8 ^ (64 + j)) 8]

/-- **Lemma 2 (general part).** `H > 2^63`, `b ≤ 2` ⇒ `R_b(H) ≤ 2^(H/4)`. -/
theorem revlem_large (b : Int) (H : Nat) (hH : 2 ^ 63 < H) (hb : b ≤ 2) :
    RevBound b H (2 ^ (H / 4)) := by
  have h1 := Nat.log2_self_le (show H - 1 ≠ 0 by omega)
  have h2 := @Nat.lt_log2_self (H - 1)
  generalize Nat.log2 (H - 1) = q at h1 h2
  have hq : 63 ≤ q := by
    rcases Nat.lt_or_ge q 63 with h | h
    · have := pow2_mono (show q + 1 ≤ 63 by omega); omega
    · exact h
  have hHp : H ≤ 2 ^ (q + 1) := by omega
  have iter : ∀ t, t ≤ q + 3 → RevBound (-((q + 1 : Nat) : Int) + t) H (2 ^ eseq (q + 1) t) := fun t => by
    induction t with
    | zero => intro _; simpa [eseq] using (rev_floor _ H (q + 1) (by omega) hHp (Int.le_refl _)).mono hHp
    | succ t ih =>
      intro ht
      have hprev := ih (by omega)
      rw [← show -((q + 1 : Nat) : Int) + ((t + 1 : Nat) : Int) - 1 = -((q + 1 : Nat) : Int) + t by omega] at hprev
      exact rev_step_exp _ H _ (by omega) (Nat.le_trans (by omega) (eseq_ge (q + 1) t))
        (Nat.le_trans hHp (pow2_mono (eseq_ge (q + 1) t))) hprev
  have h2b := iter (q + 3) (Nat.le_refl _)
  rw [show -((q + 1 : Nat) : Int) + ((q + 3 : Nat) : Int) = 2 by omega] at h2b
  apply (h2b.anti_b hb).mono; apply pow2_mono
  have hb1 := eseq_bound (q + 1) (q + 1 + 2); rw [Nat.pow_add] at hb1
  have hb2 := pow_final (q + 1) (by omega)
  rw [show (8 : Nat) ^ (q + 1) = 2 ^ (q + 1) * 4 ^ (q + 1) from Nat.mul_pow 2 4 (q + 1)] at hb2
  have hc : 4 ^ (q + 1) * (16 * (3 * eseq (q + 1) (q + 3) + 4)) ≤ 4 ^ (q + 1) * (6 * 2 ^ (q + 1)) :=
    calc 4 ^ (q + 1) * (16 * (3 * eseq (q + 1) (q + 3) + 4))
        = 4 ^ (q + 1) * 4 ^ 2 * (3 * eseq (q + 1) (q + 1 + 2) + 4) := by rw [Nat.mul_assoc]
      _ ≤ 7 ^ (q + 1 + 2) * (3 * (q + 1) + 4) := hb1
      _ ≤ 6 * (2 ^ (q + 1) * 4 ^ (q + 1)) := hb2
      _ = 4 ^ (q + 1) * (6 * 2 ^ (q + 1)) := by rw [Nat.mul_comm (2 ^ (q + 1)), Nat.mul_left_comm]
  have := Nat.le_of_mul_le_mul_left hc (Nat.pow_pos (by decide))
  have := pow2_pred (show 1 ≤ q + 1 by omega); omega

end Cand
end DR

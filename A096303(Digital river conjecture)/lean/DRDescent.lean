/-
  A096303 proof candidate, Proposition 7: the base `P₀(1024)` (`descent_base`, the finite check
  `base` after the initial reduction) and the analytic window `signed_window`.
  Ported from `digest/digest1` (`BaseLib`, `Base`, `Descent`).
-/
import DRSigned

namespace DR
namespace Cand

/-! ## Small helpers (from `digest1`'s `Core`, `Late`, `BaseLib`) -/

theorem pow2_pred {n : Nat} (hn : 1 ≤ n) : 2 ^ n = 2 * 2 ^ (n - 1) := by
  have e : n = (n - 1) + 1 := by omega
  conv => lhs; rw [e]
  rw [Nat.pow_succ]; omega

theorem lin_le_pow_from (a b n0 : Nat) (h0 : a * n0 + b ≤ 2 ^ n0) (ha : a ≤ 2 ^ n0) :
    ∀ n, n0 ≤ n → a * n + b ≤ 2 ^ n := by
  intro n hn
  obtain ⟨j, rfl⟩ : ∃ j, n = n0 + j := ⟨n - n0, by omega⟩
  clear hn
  induction j with
  | zero => simpa using h0
  | succ j ih =>
    have hm : a * (n0 + j + 1) + b = a * (n0 + j) + b + a := by rw [Nat.mul_succ]; omega
    have hpow := pow2_mono (show n0 ≤ n0 + j by omega)
    rw [← Nat.add_assoc, Nat.pow_succ, hm]; omega

theorem signedSeg_step_last (K e lo : Nat) (n : Nat) (y : Int) :
    signedSeg K e lo (n + 1) y = signedStep K e (lo + 1) (signedSeg K e (lo + 1) n y) := by
  have := signedSeg_split K e lo 1 n y
  rw [Nat.add_comm 1 n] at this; rw [this]; rfl

theorem runW_step_at (b : Int) (H n k Y : Nat) :
    runW b H n (k + 1) Y = revStep b H (2 ^ n - 1 - k) (runW b H n k Y) := rfl

theorem rev_seg_bound {b : Int} {H M : Nat} (hB : RevBound b H M) (n k0 : Nat)
    (Y : Nat → Nat) (h0 : Y 0 ≤ H)
    (hstep : ∀ t, k0 + t < 2 ^ n → Y (t + 1) ≤ revStep b H (2 ^ n - 1 - (k0 + t)) (Y t)) :
    ∀ t, k0 + t ≤ 2 ^ n → Y t ≤ runW b H n (k0 + t) H ∧ Y t ≤ M := by
  have key : ∀ t, k0 + t ≤ 2 ^ n → Y t ≤ runW b H n (k0 + t) H := by
    intro t; induction t with
    | zero => intro _; simp only [Nat.add_zero]; exact Nat.le_trans h0 (runW_ge b H n k0 H (Nat.le_refl H))
    | succ t ih =>
      intro ht; rw [show k0 + (t + 1) = (k0 + t) + 1 by omega, runW_step_at]
      exact Nat.le_trans (hstep t (by omega)) (revStep_mono (Int.le_refl b) (ih (by omega)))
  intro t ht; exact ⟨key t ht, Nat.le_trans (key t ht) (hB n (k0 + t) ht)⟩

/-- Reverse domination on a decreasing clock `t = t0, t0 − 1, …` (using `s₂(t − 1)`). -/
theorem rev_dec_bound {b : Int} {H M : Nat} (hB : RevBound b H M) (n t0 : Nat) (ht0 : t0 ≤ 2 ^ n)
    (Y : Nat → Nat) (h0 : Y 0 ≤ H)
    (hstep : ∀ j, j < t0 → Y (j + 1) ≤ revStep b H (t0 - 1 - j) (Y j)) :
    ∀ j, j ≤ t0 → Y j ≤ M := fun j hj =>
  (rev_seg_bound hB n (2 ^ n - t0) Y h0 (fun t ht => by
    rw [show 2 ^ n - 1 - (2 ^ n - t0 + t) = t0 - 1 - t by omega]; exact hstep t (by omega))
    j (by omega)).2

/-- Lemma 3's return, from the late-start check: `FwdRet` at every `j ≥ 6p + 3`. -/
theorem fwd_ret_from (p j : Nat) (hp : 2 ≤ p) (hj : 6 * p + 3 ≤ j) :
    FwdRet 0 (2 ^ p) ((2 ^ p) ^ 3) j :=
  (asc_fwd p hp).up j hj

/-! ## Fast stamped-array checker for `P₀(1024)` (`t = 32768 → 22755`) -/

def baseW : Nat := 12289 -- covers `[-4096, 8192]` shifted by `+4096`

def baseStepN (t x : Nat) : Nat :=
  let y : Int := (x : Int) - 4096
  (signedStep 1024 0 t y + 4096).toNat

def stepGo (t : Nat) : List Nat → Array Nat → List Nat → Option (Array Nat × List Nat)
  | [], seen, acc => some (seen, acc)
  | x :: xs, seen, acc =>
    let v := baseStepN t x
    if h : v < seen.size then
      if seen[v] == t then stepGo t xs seen acc
      else stepGo t xs (seen.set v t h) (v :: acc)
    else none

def baseLoop : Nat → Nat → Array Nat → List Nat → Bool
  | _, 0, _, xs => match xs with | [v] => v == 962 + 4096 | _ => false
  | t, m + 1, seen, xs =>
    match stepGo t xs seen [] with
    | none => false
    | some (seen', xs') => baseLoop (t - 1) m seen' xs'

theorem stepGo_sound (t : Nat) : ∀ xs seen acc seen' xs',
    stepGo t xs seen acc = some (seen', xs') →
    seen.size = baseW →
    (∀ u, (hu : u < seen.size) → seen[u] = 0 ∨ t ≤ seen[u]) →
    (∀ u, (hu : u < seen.size) → seen[u] = t → u ∈ acc) →
    seen'.size = baseW ∧ (∀ u, (hu : u < seen'.size) → seen'[u] = 0 ∨ t ≤ seen'[u]) ∧
      (∀ u, u ∈ acc → u ∈ xs') ∧
      (∀ x, x ∈ xs → baseStepN t x ∈ xs' ∧ baseStepN t x < baseW)
  | [], seen, acc, seen', xs', h, hs, hst, _ => by
    simp only [stepGo, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨h.1 ▸ hs, h.1 ▸ hst, h.2 ▸ fun _ hu => hu, fun _ hx => nomatch hx⟩
  | x :: xs, seen, acc, seen', xs', h, hs, hst, hinv => by
    simp only [stepGo] at h
    by_cases hv : baseStepN t x < seen.size
    · rw [dif_pos hv] at h
      by_cases hmark : seen[baseStepN t x] == t
      · rw [if_pos hmark] at h
        have hmem : baseStepN t x ∈ acc := hinv _ hv (beq_iff_eq.mp hmark)
        obtain ⟨hs', hst', hacc, hxs⟩ := stepGo_sound t xs seen acc seen' xs' h hs hst hinv
        exact ⟨hs', hst', hacc, fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact ⟨hacc _ hmem, hs ▸ hv⟩
          · exact hxs z hz'⟩
      · rw [if_neg hmark] at h
        have hsz : (seen.set (baseStepN t x) t hv).size = seen.size := Array.size_set ..
        have hst' : ∀ u, (hu : u < (seen.set (baseStepN t x) t hv).size) →
            (seen.set (baseStepN t x) t hv)[u] = 0 ∨ t ≤ (seen.set (baseStepN t x) t hv)[u] := by
          intro u hu
          by_cases heq : u = baseStepN t x
          · subst heq; rw [Array.getElem_set_self]; exact Or.inr (Nat.le_refl _)
          · rw [Array.getElem_set_ne hv (hsz ▸ hu) (by omega)]
            exact hst u (hsz ▸ hu)
        have hinv' : ∀ u, (hu : u < (seen.set (baseStepN t x) t hv).size) →
            (seen.set (baseStepN t x) t hv)[u] = t → u ∈ baseStepN t x :: acc := by
          intro u hu htu
          by_cases heq : u = baseStepN t x
          · subst heq; exact List.mem_cons_self ..
          · rw [Array.getElem_set_ne hv (hsz ▸ hu) (by omega)] at htu
            exact List.mem_cons_of_mem _ (hinv u (hsz ▸ hu) htu)
        obtain ⟨hs', hst'', hacc, hxs⟩ := stepGo_sound t xs _ _ seen' xs' h (hsz.trans hs) hst' hinv'
        exact ⟨hs', hst'', fun u hu => hacc u (List.mem_cons_of_mem _ hu), fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact ⟨hacc _ (List.mem_cons_self ..), hs ▸ hv⟩
          · exact hxs z hz'⟩
    · rw [dif_neg hv] at h; cases h

theorem baseLoop_sound : ∀ m t seen xs, baseLoop t m seen xs = true → m ≤ t → t ≤ 32768 →
    seen.size = baseW → (∀ u, (hu : u < seen.size) → seen[u] = 0 ∨ t < seen[u]) →
    (∀ y : Int, (y + 4096).toNat ∈ xs → -4096 ≤ y → y < 8193 →
      signedSeg 1024 0 (t - m) m y = 962)
  | 0, t, seen, xs, h, _, _, _, _ => by
    simp only [baseLoop] at h
    cases xs with
    | nil => cases h
    | cons v vs =>
      cases vs with
      | cons _ _ => cases h
      | nil =>
        simp only [beq_iff_eq] at h; subst h
        intro y hy h1 h2; simp only [List.mem_singleton] at hy
        simp only [signedSeg]; omega
  | m + 1, t, seen, xs, h, hmt, ht32, hsize, hfresh => by
    simp only [baseLoop] at h
    cases hs : stepGo t xs seen [] with
    | none => rw [hs] at h; cases h
    | some p =>
      rw [hs] at h
      obtain ⟨hsize', hst', _, hxs⟩ := stepGo_sound t xs seen [] p.1 p.2 hs hsize
        (fun u hu => (hfresh u hu).elim Or.inl (fun hl => Or.inr (Nat.le_of_lt hl)))
        (fun u hu ht => by rcases hfresh u hu with h0 | hgt <;> omega)
      have hfresh' : ∀ u, (hu : u < p.1.size) → p.1[u] = 0 ∨ t - 1 < p.1[u] := fun u hu => by
        rcases hst' u hu with h0 | hge
        · exact Or.inl h0
        · exact Or.inr (by omega)
      have ih := baseLoop_sound m (t - 1) p.1 p.2 h (by omega) (by omega) hsize' hfresh'
      intro y hy h1 h2
      obtain ⟨hmem, hltW⟩ := hxs (y + 4096).toNat hy
      have hseg_eq : signedSeg 1024 0 (t - (m + 1)) (m + 1) y =
          signedSeg 1024 0 (t - 1 - m) m (signedStep 1024 0 t y) := by
        simp only [signedSeg]
        rw [show t - (m + 1) + m + 1 = t by omega, show t - (m + 1) = t - 1 - m by omega]
      rw [hseg_eq]
      have hlo0 : 0 ≤ signedStep 1024 0 t y + 4096 := by
        unfold signedStep
        have : s2 (t - 1) ≤ 15 := s2_le_of_lt_pow 15 (t - 1) (by omega)
        by_cases hyn : y < 0
        · have := s2_le_of_lt_pow 12 (-1 - y).toNat (by omega)
          rw [if_neg (by omega)]; simp only [Nat.add_zero]; omega
        · rw [if_pos (by omega)]; omega
      have hbe : baseStepN t (y + 4096).toNat = (signedStep 1024 0 t y + 4096).toNat := by
        simp only [baseStepN]; rw [show (((y + 4096).toNat : Nat) : Int) - 4096 = y by omega]
      rw [hbe] at hmem hltW; unfold baseW at hltW
      exact ih (signedStep 1024 0 t y) hmem (by omega) (by omega)

def baseOk : Bool := baseLoop 32768 10014 (Array.replicate baseW 0) (List.range baseW)

/-! ## Shared initial reduction for `K = 2^k`, `k ≥ 10` -/

theorem init_params (k : Nat) (hk : 10 ≤ k) :
    10 * (k + 3) + 1 < 2 ^ k / 4 ∧
    (8 * 2 ^ k) ^ 10 < (2 ^ k / 8) * 2 ^ (2 ^ k / 8) ∧
    20 * 2 ^ k ≤ (8 * 2 ^ k) ^ 10 := by
  have hK4 : 2 ^ k = 4 * (2 ^ k / 4) := by
    have h1 := pow2_pred (show 1 ≤ k by omega)
    have h2 : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
      rw [pow2_pred (show 1 ≤ k - 1 by omega), show k - 1 - 1 = k - 2 by omega]
    omega
  have hK8 : 2 ^ k = 8 * (2 ^ k / 8) ∧ 2 ^ k / 8 = 2 ^ (k - 3) := by
    have h1 := pow2_pred (show 1 ≤ k by omega)
    have h2 : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
      rw [pow2_pred (show 1 ≤ k - 1 by omega), show k - 1 - 1 = k - 2 by omega]
    have h3 : 2 ^ (k - 2) = 2 * 2 ^ (k - 3) := by
      rw [pow2_pred (show 1 ≤ k - 2 by omega), show k - 2 - 1 = k - 3 by omega]
    omega
  have h1 : 10 * (k + 3) + 1 < 2 ^ k / 4 := by
    have := lin_le_pow_from 40 125 10 (by decide) (by decide) k hk; omega
  have h2 : (8 * 2 ^ k) ^ 10 < (2 ^ k / 8) * 2 ^ (2 ^ k / 8) := by
    have hlin := lin_le_pow_from 72 272 10 (by decide) (by decide) k hk
    have he1 : 8 * 2 ^ k = 2 ^ (k + 3) := by rw [Nat.pow_add]; omega
    have he2 : (2 ^ (k + 3)) ^ 10 = 2 ^ (10 * k + 30) := by
      rw [← Nat.pow_mul]; congr 1; omega
    have hpow : 2 ^ (10 * k + 30) < 2 ^ (k - 3 + 2 ^ k / 8) := by
      have hle := pow2_mono (show 10 * k + 30 + 1 ≤ k - 3 + 2 ^ k / 8 by omega)
      have := Nat.pow_succ 2 (10 * k + 30)
      have := Nat.two_pow_pos (10 * k + 30)
      omega
    rw [he1, he2, hK8.2, ← Nat.pow_add]; rwa [hK8.2] at hpow
  have h3 : 20 * 2 ^ k ≤ (8 * 2 ^ k) ^ 10 := by
    have he1 : 8 * 2 ^ k = 2 ^ (k + 3) := by rw [Nat.pow_add]; omega
    have he2 : (2 ^ (k + 3)) ^ 10 = 2 ^ (10 * k + 30) := by
      rw [← Nat.pow_mul]; congr 1; omega
    have hle := pow2_mono (show k + 5 ≤ 10 * k + 30 by omega)
    have h32 : 2 ^ (k + 5) = 32 * 2 ^ k := by
      rw [Nat.pow_add, show (2 : Nat) ^ 5 = 32 from rfl, Nat.mul_comm]
    rw [he1, he2]; omega
  exact ⟨h1, h2, h3⟩

theorem init_reduction (k e : Nat) (hk : 10 ≤ k) (he : e ≤ 1) (y : Int)
    (hy1 : -(((8 * 2 ^ k) ^ 10 : Nat) : Int) ≤ y) (hy2 : y ≤ ((20 * 2 ^ k : Nat) : Int)) :
    -((2 ^ k / 2 : Nat) : Int) ≤ signedSeg (2 ^ k) e (2 ^ (2 ^ k / 2) - 2 ^ (2 ^ k / 8)) (2 ^ (2 ^ k / 8)) y ∧
    signedSeg (2 ^ k) e (2 ^ (2 ^ k / 2) - 2 ^ (2 ^ k / 8)) (2 ^ (2 ^ k / 8)) y < ((2 ^ k : Nat) : Int) := by
  let K := 2 ^ k
  let lo := 2 ^ (K / 2) - 2 ^ (K / 8)
  change -((K / 2 : Nat) : Int) ≤ signedSeg K e lo (2 ^ (K / 8)) y ∧ signedSeg K e lo (2 ^ (K / 8)) y < (K : Int)
  have ⟨hdig, hsteps, h20⟩ := init_params k hk
  have hKpos : 1 ≤ K := Nat.two_pow_pos k
  have hK2 : K = 2 * (K / 2) := by
    have := pow2_pred (show 1 ≤ k by omega); change 2 ^ k = _; omega
  have hK4 : K = 4 * (K / 4) := by
    have := pow2_pred (show 1 ≤ k by omega)
    have : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by rw [pow2_pred (show 1 ≤ k - 1 by omega), show k - 1 - 1 = k - 2 by omega]
    change 2 ^ k = _; omega
  have hK8 : K = 8 * (K / 8) := by
    have := pow2_pred (show 1 ≤ k by omega)
    have : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by rw [pow2_pred (show 1 ≤ k - 1 by omega), show k - 1 - 1 = k - 2 by omega]
    have : 2 ^ (k - 2) = 2 * 2 ^ (k - 3) := by rw [pow2_pred (show 1 ≤ k - 2 by omega), show k - 2 - 1 = k - 3 by omega]
    change 2 ^ k = _; omega
  have hU_le : 2 ^ (K / 8) ≤ 2 ^ (K / 2) := pow2_mono (by omega)
  have hB_pow : (8 * K) ^ 10 = 2 ^ (10 * (k + 3)) := by
    have : 8 * K = 2 ^ (k + 3) := by rw [Nat.pow_add]; omega
    rw [this, ← Nat.pow_mul]; congr 1; omega
  let bad : Int → Nat := fun z =>
    if z < -((K / 2 : Nat) : Int) then (-((K / 2 : Nat) : Int) - z).toNat
    else if (K : Int) ≤ z then (z - (K : Int) + 1).toNat
    else 0
  have step_bound : ∀ t z, lo < t → t ≤ 2 ^ (K / 2) →
      -(((8 * K) ^ 10 : Nat) : Int) ≤ z → z ≤ (((8 * K) ^ 10 : Nat) : Int) →
      -(((8 * K) ^ 10 : Nat) : Int) ≤ signedStep K e t z ∧
      signedStep K e t z ≤ (((8 * K) ^ 10 : Nat) : Int) ∧
      (bad (signedStep K e t z) = 0 ∨ bad (signedStep K e t z) + K / 8 ≤ bad z) := by
    intro t z ht1 ht2 hz1 hz2
    have hst_lo : 3 * (K / 8) ≤ s2 (t - 1) := by
      have hc := s2_compl (K / 2) (2 ^ (K / 2) - 1 - (t - 1)) (by omega)
      rw [show 2 ^ (K / 2) - 1 - (2 ^ (K / 2) - 1 - (t - 1)) = t - 1 by omega] at hc
      have := s2_le_of_lt_pow (K / 8) (2 ^ (K / 2) - 1 - (t - 1)) (by omega)
      omega
    have hst_hi : s2 (t - 1) ≤ K / 2 := s2_le_of_lt_pow (K / 2) (t - 1) (by omega)
    have hste_hi : s2 (t - 1 + e) ≤ K / 2 := by
      rcases Nat.lt_or_ge (t - 1 + e) (2 ^ (K / 2)) with h | h
      · exact s2_le_of_lt_pow (K / 2) _ h
      · rw [show t - 1 + e = 2 ^ (K / 2) by omega, s2_pow]; omega
    unfold signedStep
    have hs_lo_b := hz1
    have hs_hi_b := hz2
    by_cases hneg : z < 0
    · have hs : s2 (-1 - z).toNat ≤ 10 * (k + 3) := s2_le_of_lt_pow (10 * (k + 3)) _ (by rw [← hB_pow]; omega)
      rw [if_neg (by omega)]
      have hinc : (K / 4 : Int) ≤ (K : Int) - s2 (-1 - z).toNat - s2 (t - 1 + e) := by omega
      have hhi : z + K - s2 (-1 - z).toNat - s2 (t - 1 + e) < (K : Int) := by omega
      have hlo_b : -(((8 * K) ^ 10 : Nat) : Int) ≤ z + K - s2 (-1 - z).toNat - s2 (t - 1 + e) := by
        have := hinc; omega
      have hbad : bad (z + K - s2 (-1 - z).toNat - s2 (t - 1 + e)) = 0 ∨
          bad (z + K - s2 (-1 - z).toNat - s2 (t - 1 + e)) + K / 8 ≤ bad z := by
        let z' := z + K - s2 (-1 - z).toNat - s2 (t - 1 + e)
        show bad z' = 0 ∨ bad z' + K / 8 ≤ bad z
        by_cases h2 : z' < -((K / 2 : Nat) : Int)
        · right
          have h1 : z < -((K / 2 : Nat) : Int) := by omega
          simp only [bad, if_pos h1, if_pos h2]; omega
        · left
          simp only [bad, if_neg h2, if_neg (by omega : ¬ (K : Int) ≤ z')]
      have hK_le_B : K ≤ (8 * K) ^ 10 := by
        have : 20 * K ≤ (8 * K) ^ 10 := h20; omega
      exact ⟨hlo_b, by omega, hbad⟩
    · have hs : s2 z.toNat ≤ 10 * (k + 3) := by
        rcases Nat.lt_or_ge z.toNat ((8 * K) ^ 10) with h | h
        · exact s2_le_of_lt_pow (10 * (k + 3)) _ (by rw [← hB_pow]; omega)
        · have : z.toNat = 2 ^ (10 * (k + 3)) := by rw [← hB_pow]; omega
          rw [this, s2_pow]; omega
      rw [if_pos (by omega)]
      have hdec : (K / 8 : Int) ≤ (s2 (t - 1) : Int) - (s2 z.toNat : Int) := by omega
      have hlo_b : -(((8 * K) ^ 10 : Nat) : Int) ≤ z + s2 z.toNat - s2 (t - 1) := by
        have hK_le_B : K / 2 ≤ (8 * K) ^ 10 := by
          have : 20 * K ≤ (8 * K) ^ 10 := h20; omega
        omega
      have hhi_b : z + s2 z.toNat - s2 (t - 1) ≤ (((8 * K) ^ 10 : Nat) : Int) := by omega
      have hbad : bad (z + s2 z.toNat - s2 (t - 1)) = 0 ∨
          bad (z + s2 z.toNat - s2 (t - 1)) + K / 8 ≤ bad z := by
        let z' := z + s2 z.toNat - s2 (t - 1)
        show bad z' = 0 ∨ bad z' + K / 8 ≤ bad z
        by_cases h4 : (K : Int) ≤ z'
        · right
          have h2 : (K : Int) ≤ z := by omega
          simp only [bad, if_neg (by omega : ¬ z < -((K / 2 : Nat) : Int)), if_pos h2,
            if_neg (by omega : ¬ z' < -((K / 2 : Nat) : Int)), if_pos h4]; omega
        · left
          simp only [bad, if_neg (by omega : ¬ z' < -((K / 2 : Nat) : Int)), if_neg h4]
      exact ⟨hlo_b, hhi_b, hbad⟩
  have run_bad : ∀ m z, m ≤ 2 ^ (K / 8) →
      -(((8 * K) ^ 10 : Nat) : Int) ≤ z → z ≤ (((8 * K) ^ 10 : Nat) : Int) →
      -(((8 * K) ^ 10 : Nat) : Int) ≤ signedSeg K e lo m z ∧
      signedSeg K e lo m z ≤ (((8 * K) ^ 10 : Nat) : Int) ∧
      (bad (signedSeg K e lo m z) = 0 ∨ bad (signedSeg K e lo m z) + m * (K / 8) ≤ bad z) := by
    intro m; induction m with
    | zero => intro z _ h1 h2; exact ⟨h1, h2, Or.inr (by simp [signedSeg])⟩
    | succ m ih =>
      intro z hm h1 h2
      simp only [signedSeg]
      have ⟨a1, a2, ab⟩ := step_bound (lo + m + 1) z (by omega) (by omega) h1 h2
      obtain ⟨b1, b2, bb⟩ := ih (signedStep K e (lo + m + 1) z) (by omega) a1 a2
      refine ⟨b1, b2, ?_⟩
      rcases bb with hz0 | hbd
      · exact Or.inl hz0
      · rcases ab with hz0' | hab
        · rw [hz0'] at hbd
          have hzero : ∀ k w, k ≤ 2 ^ (K / 8) → bad w = 0 →
              -(((8 * K) ^ 10 : Nat) : Int) ≤ w → w ≤ (((8 * K) ^ 10 : Nat) : Int) →
              bad (signedSeg K e lo k w) = 0 := by
            intro k; induction k with
            | zero => intro w _ hw _ _; exact hw
            | succ k ihk =>
              intro w hk hw hw1 hw2
              simp only [signedSeg]
              have ⟨c1, c2, cb⟩ := step_bound (lo + k + 1) w (by omega) (by omega) hw1 hw2
              have h0' : bad (signedStep K e (lo + k + 1) w) = 0 := by
                rcases cb with h | h
                · exact h
                · rw [hw] at h; omega
              exact ihk _ (by omega) h0' c1 c2
          exact Or.inl (hzero m _ (by omega) hz0' a1 a2)
        · right
          have hmul : (m + 1) * (K / 8) = m * (K / 8) + K / 8 := Nat.succ_mul m (K / 8)
          omega
  have hy2' : y ≤ (((8 * K) ^ 10 : Nat) : Int) := by
    have : 20 * K ≤ (8 * K) ^ 10 := h20
    change y ≤ ((20 * K : Nat) : Int) at hy2; omega
  obtain ⟨_, _, hres⟩ := run_bad (2 ^ (K / 8)) y (Nat.le_refl _) hy1 hy2'
  have hbad0 : bad (signedSeg K e lo (2 ^ (K / 8)) y) = 0 := by
    rcases hres with h0 | hle
    · exact h0
    · have hby : bad y ≤ (8 * K) ^ 10 := by
        have hK_le_B : K / 2 ≤ (8 * K) ^ 10 := by have : 20 * K ≤ (8 * K) ^ 10 := h20; omega
        have hy1' : -(((8 * K) ^ 10 : Nat) : Int) ≤ y := hy1
        simp only [bad]
        by_cases h1 : y < -((K / 2 : Nat) : Int)
        · rw [if_pos h1]; omega
        · rw [if_neg h1]
          by_cases h2 : (K : Int) ≤ y
          · rw [if_pos h2]; omega
          · rw [if_neg h2]; omega
      have hmul : 2 ^ (K / 8) * (K / 8) = (K / 8) * 2 ^ (K / 8) := Nat.mul_comm _ _
      have hlt : (8 * K) ^ 10 < (K / 8) * 2 ^ (K / 8) := hsteps
      have h1 : (K / 8) * 2 ^ (K / 8) ≤ bad y := by
        rw [hmul] at hle; exact Nat.le_trans (Nat.le_add_left _ _) hle
      exact absurd (Nat.lt_of_lt_of_le hlt (Nat.le_trans h1 hby)) (Nat.lt_irrefl _)
  simp only [bad] at hbad0
  split at hbad0
  · omega
  · split at hbad0 <;> omega

theorem signedSeg_lower_half (k e : Nat) (hk : 10 ≤ k) (he : e ≤ 1) :
    let K := 2 ^ k
    ∀ n lo y, lo + n ≤ 2 ^ (K / 2) → -((K / 2 : Nat) : Int) ≤ y →
      -((K / 2 : Nat) : Int) ≤ signedSeg K e lo n y := by
  intro K n; induction n with
  | zero => intro _ y _ hy; exact hy
  | succ n ih =>
    intro lo y hn hy
    rw [signedSeg_step_last]
    have hK2 : K = 2 * (K / 2) := by
      have := pow2_pred (show 1 ≤ k by omega); change 2 ^ k = _; omega
    have hst : s2 lo ≤ K / 2 := s2_le_of_lt_pow (K / 2) lo (by omega)
    have hk_le : k ≤ K / 2 := by
      have h1 := lt_two_pow' (k - 1)
      have : K / 2 = 2 ^ (k - 1) := by have := pow2_pred (show 1 ≤ k by omega); change 2 ^ k / 2 = _; omega
      omega
    have hste : s2 (lo + e) ≤ K / 2 := by
      rcases Nat.lt_or_ge (lo + e) (2 ^ (K / 2)) with h | h
      · exact s2_le_of_lt_pow (K / 2) _ h
      · rw [show lo + e = 2 ^ (K / 2) by omega, s2_pow]; omega
    have hprev := ih (lo + 1) y (by omega) hy
    unfold signedStep; rw [Nat.add_sub_cancel]
    generalize signedSeg K e (lo + 1) n y = z at hprev ⊢
    by_cases hneg : z < 0
    · have hlt_z : (-1 - z).toNat < 2 ^ k := by change (-1 - z).toNat < K; omega
      have := s2_le_of_lt_pow k (-1 - z).toNat hlt_z
      have hK2' : (2 ^ k : Nat) = 2 * (K / 2) := hK2
      rw [if_neg (by omega : ¬ 0 ≤ z)]; omega
    · rw [if_pos (by omega : 0 ≤ z)]; omega

/-! ## Finite check `base` (runs in native C via precompiled `BaseLib`) -/

private theorem base_ok : baseOk = true := by
  native_decide

private theorem base_h15 : 32768 ≤ 2 ^ 128 := by
  have := pow2_mono (show 15 ≤ 128 by omega)
  have : (2 : Nat) ^ 15 = 32768 := by decide
  omega

private theorem base_h128 : 2 ^ 128 + 2 ^ 128 ≤ 2 ^ 512 := by
  have := pow2_mono (show 129 ≤ 512 by omega)
  have : 2 ^ 129 = 2 * 2 ^ 128 := by rw [Nat.pow_succ, Nat.mul_comm]
  omega

private theorem base_up (lo0 : Nat) (hlo_le : lo0 ≤ 2 ^ 512) (h32 : 32768 ≤ lo0)
    (y0 : Int) (hinit_hi : y0 < 1024) :
    signedSeg 1024 0 32768 (lo0 - 32768) y0 ≤ 1844 := by
  let Y : Nat → Nat := fun j => max 1025 (signedSeg 1024 0 (lo0 - j) j y0).toNat
  have hY := rev_dec_bound rev_1025_1 512 lo0 hlo_le Y
    (by simp only [Y, signedSeg]; omega)
    (fun j hj => by
      have hj_lt : lo0 - j - 1 < 2 ^ 512 := by omega
      have hs := signedSeg_step_last 1024 0 (lo0 - (j + 1)) j y0
      rw [show lo0 - (j + 1) + 1 = lo0 - j by omega] at hs
      simp only [Y]; rw [hs]; unfold signedStep revStep
      have hst := s2_le_of_lt_pow 512 (lo0 - j - 1) hj_lt
      rw [show lo0 - 1 - j = lo0 - j - 1 by omega]
      by_cases hneg : signedSeg 1024 0 (lo0 - j) j y0 < 0
      · rw [if_neg (by omega)]; simp only [Nat.add_zero]; omega
      · rw [if_pos (by omega)]
        have hG := step_le_G (show (signedSeg 1024 0 (lo0 - j) j y0).toNat ≤ max 1025 (signedSeg 1024 0 (lo0 - j) j y0).toNat by omega)
        unfold step at hG; omega)
    (lo0 - 32768) (Nat.sub_le _ _)
  simp only [Y, show lo0 - (lo0 - 32768) = 32768 by omega] at hY
  omega

/- The base works at clocks below `2^512`; unification compares a few of these powers, so the
   two assembly proofs allow evaluating `2^512` (a 155-digit literal) instead of warning. -/
set_option exponentiation.threshold 600 in
private theorem base_mid (y : Int)
    (hy1 : -(((8 * 1024) ^ 10 : Nat) : Int) ≤ y) (hy2 : y ≤ ((20 * 1024 : Nat) : Int)) :
    -4096 ≤ signedSeg 1024 0 32768 (2 ^ 512 - 32768) y ∧
    signedSeg 1024 0 32768 (2 ^ 512 - 32768) y < 8193 := by
  have h1024 : (1024 : Nat) = 2 ^ 10 := rfl
  have h15 := base_h15
  have h128 := base_h128
  let lo0 := 2 ^ 512 - 2 ^ 128
  have hsplit : 2 ^ 512 - 32768 = (lo0 - 32768) + 2 ^ 128 := by
    have : lo0 = 2 ^ 512 - 2 ^ 128 := rfl
    generalize 2 ^ 512 = U, 2 ^ 128 = V at h15 h128 this ⊢; omega
  have hadd_lo : 32768 + (lo0 - 32768) = lo0 := by
    have : lo0 = 2 ^ 512 - 2 ^ 128 := rfl
    generalize 2 ^ 512 = U, 2 ^ 128 = V at h15 h128 this ⊢; omega
  rw [hsplit, signedSeg_split, hadd_lo]
  have hinit := init_reduction 10 0 (Nat.le_refl _) (by decide) y (by simpa [h1024] using hy1) (by simpa [h1024] using hy2)
  have hinit' : -512 ≤ signedSeg 1024 0 lo0 (2 ^ 128) y ∧ signedSeg 1024 0 lo0 (2 ^ 128) y < 1024 := by
    rw [← h1024] at hinit
    change -((1024 / 2 : Nat) : Int) ≤ signedSeg 1024 0 (2 ^ (1024 / 2) - 2 ^ (1024 / 8)) (2 ^ (1024 / 8)) y ∧
      signedSeg 1024 0 (2 ^ (1024 / 2) - 2 ^ (1024 / 8)) (2 ^ (1024 / 8)) y < 1024 at hinit
    rw [show 1024 / 2 = 512 by decide, show 1024 / 8 = 128 by decide] at hinit
    exact hinit
  have hlo_le : lo0 ≤ 2 ^ 512 := Nat.sub_le _ _
  have h32 : 32768 ≤ lo0 := by
    have : lo0 = 2 ^ 512 - 2 ^ 128 := rfl
    generalize 2 ^ 512 = U, 2 ^ 128 = V at h15 h128 this ⊢; omega
  have hlow : -512 ≤ signedSeg 1024 0 32768 (lo0 - 32768) (signedSeg 1024 0 lo0 (2 ^ 128) y) :=
    signedSeg_lower_half 10 0 (Nat.le_refl _) (by decide) (lo0 - 32768) 32768
      (signedSeg 1024 0 lo0 (2 ^ 128) y)
      (by change _ ≤ 2 ^ 512; omega) hinit'.1
  have hup := base_up lo0 hlo_le h32 (signedSeg 1024 0 lo0 (2 ^ 128) y) hinit'.2
  exact ⟨by omega, by omega⟩

set_option exponentiation.threshold 600 in
/-- **Proposition 7, base case `P₀(1024)`.** -/
theorem base_1024 : Pe 0 1024 := by
  have h15 := base_h15
  have h128 := base_h128
  have hbase_eq : baseLoop 32768 10014 (Array.replicate baseW 0) (List.range baseW) = true := base_ok
  have hmerge : ∀ y₁ y₂ : Int,
      -(((8 * 1024) ^ 10 : Nat) : Int) ≤ y₁ → y₁ ≤ ((20 * 1024 : Nat) : Int) →
      -(((8 * 1024) ^ 10 : Nat) : Int) ≤ y₂ → y₂ ≤ ((20 * 1024 : Nat) : Int) →
      signedSeg 1024 0 22754 (2 ^ 512 - 22754) y₁ = signedSeg 1024 0 22754 (2 ^ 512 - 22754) y₂ := by
    intro y₁ y₂ a1 a2 b1 b2
    have hsp : 2 ^ 512 - 22754 = 10014 + (2 ^ 512 - 32768) := by
      generalize 2 ^ 512 = U, 2 ^ 128 = V at h15 h128 ⊢; omega
    rw [hsp, signedSeg_split, signedSeg_split, show 22754 + 10014 = 32768 by decide]
    obtain ⟨l1, u1⟩ := base_mid y₁ a1 a2
    obtain ⟨l2, u2⟩ := base_mid y₂ b1 b2
    have hb1 := baseLoop_sound 10014 32768 (Array.replicate baseW 0) (List.range baseW) hbase_eq (by decide) (by decide)
      (Array.size_replicate ..) (fun u hu => Or.inl (by simp [Array.getElem_replicate]))
      (signedSeg 1024 0 32768 (2 ^ 512 - 32768) y₁) (List.mem_range.mpr (by unfold baseW; omega)) l1 u1
    have hb2 := baseLoop_sound 10014 32768 (Array.replicate baseW 0) (List.range baseW) hbase_eq (by decide) (by decide)
      (Array.size_replicate ..) (fun u hu => Or.inl (by simp [Array.getElem_replicate]))
      (signedSeg 1024 0 32768 (2 ^ 512 - 32768) y₂) (List.mem_range.mpr (by unfold baseW; omega)) l2 u2
    rw [hb1, hb2]
  intro y₁ y₂ a1 a2 b1 b2
  rw [signedRun_eq_seg, signedRun_eq_seg,
      show 2 ^ (1024 / 2) = 22754 + (2 ^ 512 - 22754) by
        rw [show 1024 / 2 = 512 by decide],
      signedSeg_split, signedSeg_split, Nat.zero_add, hmerge y₁ y₂ a1 a2 b1 b2]

/-! ## Inductive reverse comparison (allows step bound to assume `Y j ≤ M`) -/

theorem rev_dec_bound_ind {b : Int} {H M : Nat} (hB : RevBound b H M) (n t0 : Nat) (ht0 : t0 ≤ 2 ^ n)
    (Y : Nat → Nat) (h0 : Y 0 ≤ H)
    (hstep : ∀ j, j < t0 → Y j ≤ M → Y (j + 1) ≤ revStep b H (t0 - 1 - j) (Y j)) :
    ∀ j, j ≤ t0 → Y j ≤ M := by
  have key : ∀ j, j ≤ t0 → Y j ≤ runW b H n (2 ^ n - t0 + j) H ∧ Y j ≤ M := by
    intro j; induction j with
    | zero =>
      intro _; simp only [Nat.add_zero]
      have h1 := Nat.le_trans h0 (runW_ge b H n (2 ^ n - t0) H (Nat.le_refl H))
      exact ⟨h1, Nat.le_trans h1 (hB n (2 ^ n - t0) (by omega))⟩
    | succ j ih =>
      intro hj
      obtain ⟨hrun, hM⟩ := ih (by omega)
      have hst := hstep j (by omega) hM
      have hle : Y (j + 1) ≤ runW b H n (2 ^ n - t0 + (j + 1)) H := by
        rw [show 2 ^ n - t0 + (j + 1) = (2 ^ n - t0 + j) + 1 by omega, runW_step_at,
            show 2 ^ n - 1 - (2 ^ n - t0 + j) = t0 - 1 - j by omega]
        exact Nat.le_trans hst (revStep_mono (Int.le_refl b) hrun)
      exact ⟨hle, Nat.le_trans hle (hB n (2 ^ n - t0 + (j + 1)) (by omega))⟩
  exact fun j hj => (key j hj).2

/-- **Round 3, §9: decreasing clocks with top bit `≥ k`.** On a dyadic block `[2^e, 2^(e+1))` the
    top bit turns coefficient 1 into 0 (`R₀(H) ≤ M`); entering the next block costs `s(2^e − 1) =
    e ≥ k`, which brings the value back to the floor (`G(M) + 1 ≤ H + k`). -/
theorem rev_top {H M : Nat} (k : Nat) (hB : RevBound 0 H M) (hGM : G M + 1 ≤ H + k) :
    ∀ t0 L, 2 ^ k ≤ L → ∀ (Y : Nat → Nat), Y 0 ≤ H →
      (∀ j, j + L < t0 → Y j ≤ M → Y (j + 1) ≤ revStep 1 H (t0 - 1 - j) (Y j)) →
      ∀ j, j + L ≤ t0 → Y j ≤ M := by
  have hHM : H ≤ M := by have := hB 0 0 (by simp); simpa [runW] using this
  intro t0
  induction t0 using Nat.strongRecOn with
  | ind t0 ih =>
  intro L hL Y h0 hstep j hj
  by_cases hsmall : t0 ≤ L
  · have : j = 0 := by omega
    subst this; omega
  have h1 := Nat.log2_self_le (show t0 - 1 ≠ 0 by have := Nat.two_pow_pos k; omega)
  have h2 := @Nat.lt_log2_self (t0 - 1)
  generalize Nat.log2 (t0 - 1) = e at h1 h2
  have hek : k ≤ e := by
    rcases Nat.lt_or_ge e k with h | h
    · have := pow2_mono (show e + 1 ≤ k by omega); omega
    · exact h
  have hpe : 2 ^ (e + 1) = 2 * 2 ^ e := by rw [Nat.pow_succ]; omega
  -- the current block, truncated at `t0 − L`
  let Y' : Nat → Nat := fun j => if j + L ≤ t0 then Y j else H
  have hblk := rev_dec_bound_ind hB e (t0 - 2 ^ e) (by omega) Y' (by simp only [Y']; split <;> omega)
    (fun j hj hM => by
      simp only [Y'] at hM ⊢
      by_cases hj1 : j + 1 + L ≤ t0
      · rw [if_pos hj1, if_pos (by omega)]
        rw [if_pos (by omega)] at hM
        have hsh : revStep 1 H (t0 - 1 - j) (Y j) = revStep 0 H (t0 - 2 ^ e - 1 - j) (Y j) := by
          have := revStep_shift 1 H e (t0 - 2 ^ e - 1 - j) (Y := Y j) (by omega)
          rw [show 2 ^ e + (t0 - 2 ^ e - 1 - j) = t0 - 1 - j by omega] at this
          rw [this]; rfl
        rw [← hsh]; exact hstep j (by omega) hM
      · rw [if_neg hj1]; exact revStep_ge _ _ _ _)
  have inblk : ∀ j, j ≤ t0 - 2 ^ e → j + L ≤ t0 → Y j ≤ M := fun j h1 h2 => by
    have := hblk j h1; simp only [Y'] at this; rwa [if_pos h2] at this
  by_cases hj1 : j ≤ t0 - 2 ^ e
  · exact inblk j hj1 hj
  -- the next blocks: back at the floor, then the induction hypothesis
  have hLe : L < 2 ^ e := by omega
  have hn1 := inblk (t0 - 2 ^ e) (Nat.le_refl _) (by omega)
  have hfloor : Y (t0 - 2 ^ e + 1) ≤ H := by
    have := hstep (t0 - 2 ^ e) (by omega) hn1
    rw [show t0 - 1 - (t0 - 2 ^ e) = 2 ^ e - 1 by omega] at this
    have hs : s2 (2 ^ e - 1) = e := by
      have := s2_compl e 0 (Nat.two_pow_pos e); rw [Nat.sub_zero, s2_zero] at this; omega
    have hG := G_mono hn1
    unfold revStep at this
    rw [hs] at this
    omega
  have := ih (2 ^ e - 1) (by omega) L hL (fun j => Y (t0 - 2 ^ e + 1 + j)) hfloor
    (fun j hj hM => by
      have := hstep (t0 - 2 ^ e + 1 + j) (by omega) hM
      rw [show t0 - 1 - (t0 - 2 ^ e + 1 + j) = 2 ^ e - 1 - 1 - j by omega] at this
      show Y (t0 - 2 ^ e + 1 + (j + 1)) ≤ _
      rw [show t0 - 2 ^ e + 1 + (j + 1) = t0 - 2 ^ e + 1 + j + 1 by omega]
      exact this)
    (j - (t0 - 2 ^ e + 1)) (by omega)
  simp only at this
  rwa [show t0 - 2 ^ e + 1 + (j - (t0 - 2 ^ e + 1)) = j by omega] at this

/-! ## Numeric bounds for Proposition 7 step (`k ≥ 1025`) -/

theorem descent_params (k : Nat) (hk : 1025 ≤ k) :
    let p := Nat.log2 (4 * k - 1) + 1
    let j0 := k - (Nat.log2 (8 * (k + 1)) + 1)
    13 ≤ p ∧
    4 * k ≤ 2 ^ p ∧ 2 ^ p < 8 * k ∧
    6 * p + 3 ≤ j0 ∧ j0 ≤ k - 2 ∧
    2 ^ j0 ≤ 2 ^ k / (8 * (k + 1)) ∧
    (2 ^ p) ^ 9 < 2 ^ k ∧
    (2 ^ p) ^ 9 + 1 ≤ (8 * (k - 1)) ^ 10 ∧
    12 * k ≤ 20 * (k - 1) ∧
    2 * p + 4 < k / 5 := by
  intro p j0
  have hlog_p : 2 ^ (p - 1) ≤ 4 * k - 1 := Nat.log2_self_le (show 4 * k - 1 ≠ 0 by omega)
  have hlt_p : 4 * k - 1 < 2 ^ p := @Nat.lt_log2_self (4 * k - 1)
  have hp_ge13 : 13 ≤ p := by
    rcases Nat.lt_or_ge p 13 with h | h
    · have := pow2_mono (show p ≤ 12 by omega)
      have : (2 : Nat) ^ 12 = 4096 := by decide
      omega
    · exact h
  have hH_hi : 2 ^ p < 8 * k := by
    have := pow2_pred (show 1 ≤ p by omega); omega
  have hlog_j : 2 ^ Nat.log2 (8 * (k + 1)) ≤ 8 * (k + 1) :=
    Nat.log2_self_le (show 8 * (k + 1) ≠ 0 by omega)
  have hlt_j : 8 * (k + 1) < 2 ^ (Nat.log2 (8 * (k + 1)) + 1) :=
    @Nat.lt_log2_self (8 * (k + 1))
  have hL_ge2 : 2 ≤ Nat.log2 (8 * (k + 1)) + 1 := by
    rcases Nat.lt_or_ge (Nat.log2 (8 * (k + 1))) 1 with h | h
    · have := pow2_mono (show Nat.log2 (8 * (k + 1)) + 1 ≤ 1 by omega); omega
    · omega
  have hL_le : Nat.log2 (8 * (k + 1)) + 1 ≤ p + 2 := by
    rcases Nat.lt_or_ge (Nat.log2 (8 * (k + 1))) (p + 2) with h | h
    · omega
    · have := pow2_mono h
      have h4 : 2 ^ (p + 2) = 4 * 2 ^ p := by rw [Nat.pow_add]; omega
      omega
  have hp_lin : 10 * p + 25 < k := by
    have h1 := lin_le_pow_from 10 55 10 (by decide) (by decide) (p - 3) (by omega)
    have h2 : 2 ^ (p - 1) = 4 * 2 ^ (p - 3) := by
      have ha := pow2_pred (show 1 ≤ p - 1 by omega)
      have hb : 2 ^ (p - 2) = 2 * 2 ^ (p - 3) := by
        rw [pow2_pred (show 1 ≤ p - 2 by omega), show p - 2 - 1 = p - 3 by omega]
      rw [show p - 1 - 1 = p - 2 by omega] at ha; omega
    omega
  have hj0_ge : 6 * p + 3 ≤ j0 := by omega
  have hj0_le : j0 ≤ k - 2 := by omega
  have hj0_div : 2 ^ j0 ≤ 2 ^ k / (8 * (k + 1)) := by
    have hmul : 8 * (k + 1) * 2 ^ j0 ≤ 2 ^ (Nat.log2 (8 * (k + 1)) + 1) * 2 ^ j0 :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt hlt_j)
    rw [← Nat.pow_add, show Nat.log2 (8 * (k + 1)) + 1 + j0 = k by omega] at hmul
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hmul)
  have hH9_lt : (2 ^ p) ^ 9 < 2 ^ k := by
    rw [← Nat.pow_mul, Nat.mul_comm]
    have := pow2_mono (show 9 * p + 1 ≤ k by omega)
    have := Nat.pow_succ 2 (9 * p)
    have := Nat.two_pow_pos (9 * p)
    omega
  have hH9_D : (2 ^ p) ^ 9 + 1 ≤ (8 * (k - 1)) ^ 10 := by
    have hH_le : 2 ^ p ≤ 16 * (k - 1) := by omega
    have h1 : (2 ^ p) ^ 9 ≤ (2 * (8 * (k - 1))) ^ 9 := by
      have : 2 * (8 * (k - 1)) = 16 * (k - 1) := by omega
      rw [this]; exact Nat.pow_le_pow_left hH_le 9
    rw [Nat.mul_pow] at h1
    have h512 : (2 : Nat) ^ 9 = 512 := by decide
    rw [h512] at h1
    have hpos : 1 ≤ (8 * (k - 1)) ^ 9 := Nat.pow_le_pow_left (show 1 ≤ 8 * (k - 1) by omega) 9
    have h2 : (8 * (k - 1)) ^ 10 = (8 * (k - 1)) ^ 9 * (8 * (k - 1)) := Nat.pow_succ _ 9
    have h3 : 513 * (8 * (k - 1)) ^ 9 ≤ (8 * (k - 1)) ^ 9 * (8 * (k - 1)) := by
      rw [Nat.mul_comm 513]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  exact ⟨hp_ge13, by omega, hH_hi, hj0_ge, hj0_le, hj0_div, hH9_lt, hH9_D, by omega, by omega⟩

/-! ## Dyadic late-start persistence helper (reused by Phase B, Phase C, and Section 5) -/

theorem dyadic_stay (k p j0 : Nat) (hp : 13 ≤ p) (hj0_p : 6 * p + 3 ≤ j0)
    (V : Nat → Int)
    (hstep : ∀ n, n < 2 ^ k → 0 ≤ V n → V n < ((2 ^ k : Nat) : Int) → V (n + 1) = diagStep n (V n))
    (hreenter : ∀ n, n < 2 ^ k → (V n < 0 ∨ ((2 ^ k : Nat) : Int) ≤ V n) →
      0 ≤ V (n + 1) → V (n + 1) ≤ ((2 ^ p : Nat) : Int))
    (hinit : ∃ s, 2 ^ j0 ≤ s ∧ s < 2 ^ k ∧ 0 ≤ V s ∧ V s ≤ ((2 ^ p : Nat) : Int)) :
    V (2 ^ k) < 0 ∨ ((2 ^ k : Nat) : Int) ≤ V (2 ^ k) ∨ V (2 ^ k) ≤ ((2 ^ p : Nat) : Int) := by
  let Y : Nat → Nat := fun n => (V n).toNat
  have hY_step : ∀ j u, u < 2 ^ j → 2 ^ j + u < 2 ^ k → Y (2 ^ j + u) ≤ (2 ^ p) ^ 3 →
      Y (2 ^ j + u + 1) ≤ max (2 ^ p) (G (Y (2 ^ j + u)) - s2 u) := by
    intro j u hur hlt hYs
    by_cases hin : 0 ≤ V (2 ^ j + u) ∧ V (2 ^ j + u) < ((2 ^ k : Nat) : Int)
    · have hs := hstep (2 ^ j + u) hlt hin.1 hin.2
      have hVY : (Y (2 ^ j + u) : Int) = V (2 ^ j + u) := by change ((V (2 ^ j + u)).toNat : Int) = _; omega
      have hG : Y (2 ^ j + u) + s2 (Y (2 ^ j + u)) ≤ G (Y (2 ^ j + u)) := by
        have := step_le_G (Nat.le_refl (Y (2 ^ j + u))); unfold step at this; exact this
      have hs2 := s2_add_pow j u hur
      change (V (2 ^ j + u + 1)).toNat ≤ _
      rw [hs]; unfold diagStep; rw [hs2]
      change (V (2 ^ j + u) + (s2 (Y (2 ^ j + u)) : Int) + 1 - (1 + s2 u : Nat)).toNat ≤ _
      omega
    · by_cases hin' : 0 ≤ V (2 ^ j + u + 1)
      · have hr := hreenter (2 ^ j + u) hlt (by omega) hin'
        change (V (2 ^ j + u + 1)).toNat ≤ _; omega
      · change (V (2 ^ j + u + 1)).toNat ≤ _; omega
  have hrun_block : ∀ j t0, j0 ≤ j → j < k → t0 < 2 ^ j →
      Y (2 ^ j + t0) ≤ 2 ^ p → Y (2 ^ (j + 1)) ≤ 2 ^ p := by
    intro j t0 hj1 hj2 ht0 h0
    have hret := fwd_ret_from p j (by omega) (by omega)
    have hkey : ∀ s, t0 + s ≤ 2 ^ j → Y (2 ^ j + (t0 + s)) ≤ ascRun (2 ^ p) (t0 + s) := by
      intro s; induction s with
      | zero => intro _; simp only [Nat.add_zero]; exact Nat.le_trans h0 (ascRun_ge _ _)
      | succ s ihs =>
        intro hs
        have hprev := ihs (by omega)
        have hprev_b : Y (2 ^ j + (t0 + s)) ≤ (2 ^ p) ^ 3 := Nat.le_trans hprev (asc p (by omega) (t0 + s))
        have hlt_s : 2 ^ j + (t0 + s) < 2 ^ k := by
          have : 2 ^ (j + 1) ≤ 2 ^ k := pow2_mono (by omega)
          rw [Nat.pow_succ] at this; omega
        have hst := hY_step j (t0 + s) (by omega) hlt_s hprev_b
        have hG := G_mono hprev
        rw [show t0 + (s + 1) = (t0 + s) + 1 by omega, show 2 ^ j + ((t0 + s) + 1) = 2 ^ j + (t0 + s) + 1 by omega]
        simp only [ascRun]; omega
    have hlast := hkey (2 ^ j - t0) (by omega)
    rw [show t0 + (2 ^ j - t0) = 2 ^ j by omega,
        show 2 ^ j + 2 ^ j = 2 ^ (j + 1) by rw [Nat.pow_succ]; omega,
        ascRun_eq, hret.2] at hlast
    exact hlast
  obtain ⟨s0, hs0_lo, hs0_hi, _, hs0_le⟩ := hinit
  have hiter : ∀ j t0, j0 ≤ j → j < k → t0 < 2 ^ j → Y (2 ^ j + t0) ≤ 2 ^ p →
      ∀ e, j + 1 + e ≤ k → Y (2 ^ (j + 1 + e)) ≤ 2 ^ p := by
    intro j t0 hj1 hj2 ht0 h0 e; induction e with
    | zero => intro _; exact hrun_block j t0 hj1 hj2 ht0 h0
    | succ e ihe =>
      intro he
      have hprev := ihe (by omega)
      have := hrun_block (j + 1 + e) 0 (by omega) (by omega) (Nat.two_pow_pos _) (by simpa using hprev)
      rwa [show j + 1 + e + 1 = j + 1 + (e + 1) by omega] at this
  let j := Nat.log2 s0
  have hj_le : 2 ^ j ≤ s0 := Nat.log2_self_le (by have := Nat.two_pow_pos j0; omega)
  have hj_lt : s0 < 2 ^ (j + 1) := @Nat.lt_log2_self s0
  have hj_ge : j0 ≤ j := by
    rcases Nat.lt_or_ge j j0 with h | h
    · have := pow2_mono (show j + 1 ≤ j0 by omega); omega
    · exact h
  have hj_lt_k : j < k := by
    rcases Nat.lt_or_ge j k with h | h
    · exact h
    · have := pow2_mono h; omega
  have hfin := hiter j (s0 - 2 ^ j) hj_ge hj_lt_k (by rw [Nat.pow_succ] at hj_lt; omega)
    (by rw [show 2 ^ j + (s0 - 2 ^ j) = s0 by omega]; change (V s0).toNat ≤ _; omega)
    (k - (j + 1)) (by omega)
  rw [show j + 1 + (k - (j + 1)) = k by omega] at hfin
  right; right; change (V (2 ^ k)).toNat ≤ 2 ^ p at hfin; omega

/-! ## Phase D helper (isolated context for instant elaboration) -/

private theorem phase_d (k e p lo_end : Nat) (hk : 1025 ≤ k) (he : e ≤ 1) (hp : 13 ≤ p)
    (hH_lo : 4 * k ≤ 2 ^ p) (hH9_lt : (2 ^ p) ^ 9 < 2 ^ k)
    (hp_le_k : p ≤ k)
    (hspec2 : RevBound 0 (2 * k) (12 * k))
    (hlo1 : 1 ≤ lo_end) (hlo_le : lo_end ≤ 2 ^ k - 1) (hlo_top : 2 ^ (k - 1) < lo_end)
    (hK_le_U : 2 ^ k ≤ 2 ^ (2 ^ k / 2))
    (st : Nat → Int)
    (hst_step : ∀ t, t < 2 ^ k → st t = signedStep (2 ^ k) e (t + 1) (st (t + 1)))
    (hhiK : st (2 ^ k) ≤ ((2 ^ k : Nat) : Int) + ((9 * k / 5 : Nat) : Int))
    (hC_end : st (2 ^ k) = -1 ∨ ((2 ^ k : Nat) : Int) - 1 - ((2 ^ p) ^ 3 : Nat) ≤ st (2 ^ k)) :
    -1 - (((2 ^ p) ^ 9 : Nat) : Int) ≤ st lo_end - ((2 ^ k : Nat) : Int) ∧
    st lo_end - ((2 ^ k : Nat) : Int) ≤ ((12 * k : Nat) : Int) := by
  let K := 2 ^ k
  have hKU : K ≤ 2 ^ (K / 2) := hK_le_U
  have h10k : 12 * k < K := by
    have := lin_le_pow_from 12 12 10 (by decide) (by decide) k (by omega)
    change 12 * k < 2 ^ k; omega
  have hH3_pow : (2 ^ p) ^ 3 = 2 ^ (3 * p) := by rw [← Nat.pow_mul, Nat.mul_comm]
  have hH9_pow : (2 ^ (3 * p)) ^ 3 = (2 ^ p) ^ 9 := by rw [← Nat.pow_mul, ← Nat.pow_mul]; congr 1; omega
  have hHp_le_H3 : 2 ^ p ≤ (2 ^ p) ^ 3 := by
    have h1 : 1 ≤ 2 ^ p := Nat.two_pow_pos p
    have h2 := Nat.mul_le_mul_left (2 ^ p) (Nat.mul_le_mul h1 h1)
    simpa [Nat.pow_succ, Nat.mul_assoc] using h2
  have hH3_lt : (2 ^ p) ^ 3 < K := by
    have h1 : 1 ≤ (2 ^ p) ^ 3 := Nat.pow_le_pow_left (Nat.two_pow_pos p) 3
    have h2 := Nat.mul_le_mul_left ((2 ^ p) ^ 3) (Nat.mul_le_mul h1 h1)
    have h3 : (2 ^ p) ^ 3 ≤ (2 ^ p) ^ 9 := by
      rw [← Nat.pow_mul, ← Nat.pow_mul]; exact pow2_mono (by omega)
    omega
  have hD_step : ∀ t, 1 ≤ t → t < K → 0 ≤ st (t + 1) → st (t + 1) < ((2 * K : Nat) : Int) →
      let z := st (t + 1) - (K : Int)
      let z' := st t - (K : Int)
      (0 ≤ z → z' = z + (s2 z.toNat : Int) + 1 - (s2 t : Int)) ∧
      (z < 0 → -1 - z' = (-1 - z) + (s2 (-1 - z).toNat : Int) - (s2 (K - 1 - t) : Int)) := by
    intro t ht1 ht2 hpos hhi z z'
    have hs := hst_step t ht2
    constructor
    · intro hz0
      have hy : (st (t + 1)).toNat = 2 ^ k + z.toNat := by change _ = K + z.toNat; omega
      change st t - K = _; rw [hs]; unfold signedStep
      rw [if_pos hpos, hy, s2_add_pow k z.toNat (by omega), Nat.add_sub_cancel]; omega
    · intro hzn
      have hw_lt : (-1 - z).toNat < 2 ^ k := by change _ < K; omega
      have hy : (st (t + 1)).toNat = 2 ^ k - 1 - (-1 - z).toNat := by change _ = K - 1 - _; omega
      have hsc := s2_compl k (-1 - z).toNat hw_lt
      have htc := s2_compl k (K - 1 - t) (by omega)
      have he_t : 2 ^ k - 1 - (K - 1 - t) = t := by change K - 1 - (K - 1 - t) = t; omega
      rw [he_t] at htc
      change -1 - (st t - K) = _; rw [hs]; unfold signedStep
      rw [if_pos hpos, hy, Nat.add_sub_cancel]; omega
  let Z : Nat → Nat := fun j => max (2 * k) (st (K - j) - (K : Int)).toNat
  let W : Nat → Nat := fun j => max ((2 ^ p) ^ 3) (-1 - (st (K - j) - (K : Int))).toNat
  have hD_init : W 1 ≤ ascRun (2 ^ (3 * p)) 1 ∧ Z 1 ≤ 2 * k := by
    rcases hC_end with hneg1 | hnear
    · have hs := hst_step (K - 1) (by omega)
      rw [show K - 1 + 1 = K by omega, hneg1] at hs
      have hste : s2 (K - 1 + e) ≤ k + 1 := by
        rcases Nat.lt_or_ge (K - 1 + e) K with h | h
        · exact Nat.le_trans (s2_le_of_lt_pow k _ h) (by omega)
        · rw [show K - 1 + e = 2 ^ k by change _ = K; omega, s2_pow]; omega
      have heq : st (K - 1) - K = -1 - (s2 (K - 1 + e) : Int) := by
        rw [hs]; unfold signedStep; rw [if_neg (by decide)]
        simp only [show (-1 - (-1 : Int)).toNat = 0 by decide, s2_zero, show K - 1 + 1 - 1 = K - 1 by omega]; omega
      refine ⟨Nat.le_trans ?_ (ascRun_ge (2 ^ (3 * p)) 1), ?_⟩
      · simp only [W, hH3_pow]; omega
      · simp only [Z]; omega
    · have hsp := hD_step (K - 1) (by omega) (by omega)
        (by rw [show K - 1 + 1 = K by omega]; change 0 ≤ st (2 ^ k); omega)
        (by rw [show K - 1 + 1 = K by omega]; change st (2 ^ k) < ((2 * K : Nat) : Int); omega)
      rw [show K - 1 + 1 = K by omega] at hsp
      by_cases hz0 : 0 ≤ st K - K
      · have heq := hsp.1 hz0
        have hlt_z : (st K - K).toNat < 2 ^ p := by change (st (2 ^ k) - K).toNat < 2 ^ p; omega
        have hs_z := s2_le_of_lt_pow p (st K - K).toNat hlt_z
        have hst_K1 : s2 (K - 1) = k := by
          have := s2_compl k 0 (Nat.two_pow_pos k); rw [Nat.sub_zero, s2_zero, Nat.add_zero] at this; exact this
        rw [hst_K1] at heq
        refine ⟨Nat.le_trans ?_ (ascRun_ge (2 ^ (3 * p)) 1), ?_⟩
        · simp only [W, hH3_pow]; change max (2 ^ (3 * p)) _ ≤ _; omega
        · simp only [Z]
          have hhi_K : st K ≤ (K : Int) + ((9 * k / 5 : Nat) : Int) := hhiK
          have hz1_le : st (K - 1) - K ≤ ((2 * k : Nat) : Int) := by omega
          omega
      · have heq := hsp.2 (by omega)
        rw [show K - 1 - (K - 1) = 0 by omega, s2_zero] at heq
        have hle_w : (-1 - (st K - K)).toNat ≤ 2 ^ (3 * p) := by
          change (-1 - (st (2 ^ k) - K)).toNat ≤ 2 ^ (3 * p); rw [← hH3_pow]; omega
        have hG : (-1 - (st K - K)).toNat + s2 (-1 - (st K - K)).toNat ≤ G (-1 - (st K - K)).toNat := by
          have := @step_le_G (-1 - (st K - K)).toNat (-1 - (st K - K)).toNat (Nat.le_refl _)
          unfold step at this; exact this
        have hGm := G_mono hle_w
        refine ⟨?_, ?_⟩
        · simp only [W, ascRun, s2_zero, Nat.sub_zero, hH3_pow]; omega
        · simp only [Z]; omega
  have hsim : ∀ j, 1 ≤ j → j ≤ K - lo_end →
      W j ≤ ascRun (2 ^ (3 * p)) j ∧
      Z j ≤ runW 0 (2 * k) (k - 1) j (2 * k) ∧
      W j ≤ (2 ^ p) ^ 9 ∧ Z j ≤ 12 * k := by
    intro j hj1; induction j with
    | zero => omega
    | succ j ih =>
      intro hj
      cases j with
      | zero =>
        have hKpos : 1 ≤ K := Nat.two_pow_pos k
        have hZ1_r := Nat.le_trans hD_init.2 (runW_ge 0 (2 * k) (k - 1) 1 (2 * k) (Nat.le_refl _))
        exact ⟨hD_init.1, hZ1_r,
          Nat.le_trans hD_init.1 (by rw [← hH9_pow]; exact asc (3 * p) (by omega) 1),
          Nat.le_trans hZ1_r (hspec2 (k - 1) 1 (Nat.two_pow_pos _))⟩
      | succ j' =>
        obtain ⟨hWj, hZj, hWb, hZb⟩ := ih (by omega) (by omega)
        have ht_ge : lo_end ≤ K - (j' + 1) - 1 := by omega
        have ht_lt : K - (j' + 1) - 1 < K := by omega
        have hpos_p : 0 ≤ st (K - (j' + 1)) := by
          simp only [W] at hWb; omega
        have hhi_p : st (K - (j' + 1)) < ((2 * K : Nat) : Int) := by
          simp only [Z] at hZb; omega
        have hsp := hD_step (K - (j' + 1) - 1) (by omega) ht_lt
          (by rw [show K - (j' + 1) - 1 + 1 = K - (j' + 1) by omega]; exact hpos_p)
          (by rw [show K - (j' + 1) - 1 + 1 = K - (j' + 1) by omega]; exact hhi_p)
        rw [show K - (j' + 1) - 1 + 1 = K - (j' + 1) by omega] at hsp
        have hW_next : W (j' + 2) ≤ ascRun (2 ^ (3 * p)) (j' + 2) := by
          simp only [W, ascRun]
          rw [show K - (j' + 2) = K - (j' + 1) - 1 by omega]
          by_cases hzn : st (K - (j' + 1)) - K < 0
          · have heq := hsp.2 hzn
            rw [show K - 1 - (K - (j' + 1) - 1) = j' + 1 by omega] at heq
            have hG : (-1 - (st (K - (j' + 1)) - K)).toNat + s2 (-1 - (st (K - (j' + 1)) - K)).toNat ≤
                G (-1 - (st (K - (j' + 1)) - K)).toNat := by
              have := @step_le_G (-1 - (st (K - (j' + 1)) - K)).toNat (-1 - (st (K - (j' + 1)) - K)).toNat (Nat.le_refl _)
              unfold step at this; exact this
            have hGm := G_mono (show (-1 - (st (K - (j' + 1)) - K)).toNat ≤ ascRun (2 ^ (3 * p)) (j' + 1) by
              simp only [W] at hWj; omega)
            rw [hH3_pow]
            have := ascRun_ge (2 ^ (3 * p)) (j' + 1)
            change max (2 ^ (3 * p)) (-1 - (st (K - (j' + 1) - 1) - K)).toNat ≤ max (2 ^ (3 * p)) (G (ascRun (2 ^ (3 * p)) (j' + 1)) - s2 (j' + 1))
            omega
          · have heq := hsp.1 (by omega)
            have hst_t := s2_le_of_lt_pow k (K - (j' + 1) - 1) ht_lt
            have : k ≤ 2 ^ (3 * p) := by rw [← hH3_pow]; omega
            rw [hH3_pow]
            have hlo_next : -1 - (st (K - (j' + 1) - 1) - K) ≤ (k : Int) := by omega
            have hge_a := ascRun_ge (2 ^ (3 * p)) (j' + 1)
            change max (2 ^ (3 * p)) (-1 - (st (K - (j' + 1) - 1) - K)).toNat ≤ max (2 ^ (3 * p)) _
            omega
        have hZ_next : Z (j' + 2) ≤ runW 0 (2 * k) (k - 1) (j' + 2) (2 * k) := by
          rw [show j' + 2 = (j' + 1) + 1 by omega, runW_step_at]
          have hsh : revStep 1 (2 * k) (K - (j' + 1) - 1) (runW 0 (2 * k) (k - 1) (j' + 1) (2 * k)) =
              revStep 0 (2 * k) (2 ^ (k - 1) - 1 - (j' + 1)) (runW 0 (2 * k) (k - 1) (j' + 1) (2 * k)) := by
            have hKk : K = 2 * 2 ^ (k - 1) := by
              change 2 ^ k = _; exact pow2_pred (by omega)
            have := revStep_shift 1 (2 * k) (k - 1) (2 ^ (k - 1) - 1 - (j' + 1))
              (Y := runW 0 (2 * k) (k - 1) (j' + 1) (2 * k)) (by omega)
            rw [show 2 ^ (k - 1) + (2 ^ (k - 1) - 1 - (j' + 1)) = K - (j' + 1) - 1 by omega] at this
            rw [this]; rfl
          rw [← hsh]
          apply Nat.le_trans _ (revStep_mono (Int.le_refl 1) hZj)
          have hgoal : Z (j' + 2) ≤ revStep 1 (2 * k) (K - (j' + 1) - 1) (Z (j' + 1)) := by
            simp only [Z]; rw [show K - (j' + 2) = K - (j' + 1) - 1 by omega]
            by_cases hz0 : 0 ≤ st (K - (j' + 1)) - K
            · have heq := hsp.1 hz0
              have hG : (st (K - (j' + 1)) - K).toNat + s2 (st (K - (j' + 1)) - K).toNat ≤
                  G (st (K - (j' + 1)) - K).toNat := by
                have := @step_le_G (st (K - (j' + 1)) - K).toNat (st (K - (j' + 1)) - K).toNat (Nat.le_refl _)
                unfold step at this; exact this
              have hGm := G_mono (show (st (K - (j' + 1)) - K).toNat ≤ max (2 * k) (st (K - (j' + 1)) - K).toNat by omega)
              unfold revStep; omega
            · have heq := hsp.2 (by omega)
              have hsw := s2_le_of_lt_pow k (-1 - (st (K - (j' + 1)) - K)).toNat (by omega)
              have hsk := s2_le_of_lt_pow k (K - 1 - (K - (j' + 1) - 1)) (by omega)
              have hz_le : st (K - (j' + 1) - 1) - K ≤ ((2 * k : Nat) : Int) := by omega
              exact Nat.le_trans (Nat.max_le.mpr ⟨Nat.le_refl _, by omega⟩) (revStep_ge 1 (2 * k) _ _)
          exact hgoal
        have hidx_le : j' + 2 ≤ 2 ^ (k - 1) := by
          have hKk : K = 2 * 2 ^ (k - 1) := by
            change 2 ^ k = _; exact pow2_pred (by omega)
          omega
        exact ⟨hW_next, hZ_next,
          Nat.le_trans hW_next (by rw [← hH9_pow]; exact asc (3 * p) (by omega) (j' + 2)),
          Nat.le_trans hZ_next (hspec2 (k - 1) (j' + 2) hidx_le)⟩
  have hres := hsim (K - lo_end) (by omega) (Nat.le_refl _)
  simp only [W, Z, show K - (K - lo_end) = lo_end by omega] at hres
  omega

private theorem phase_c_case3 (k e p : Nat) (hk : 1025 ≤ k)
    (hH_lo : 4 * k ≤ 2 ^ p) (hp_small : 2 * p + 4 < k / 5)
    (st : Nat → Int)
    (hst_step : ∀ t, t < 2 * 2 ^ k → st t = signedStep (2 ^ k) e (t + 1) (st (t + 1)))
    (hgeK : ((2 ^ k : Nat) : Int) ≤ st (2 * 2 ^ k))
    (hhi0 : st (2 * 2 ^ k) ≤ ((2 ^ k : Nat) : Int) + ((9 * k / 5 : Nat) : Int)) :
    (0 ≤ ((2 ^ k : Nat) : Int) - 1 - st (2 * 2 ^ k - 1) ∧
      ((2 ^ k : Nat) : Int) - 1 - st (2 * 2 ^ k - 1) ≤ ((k + 1 : Nat) : Int)) ∨
    (0 ≤ ((2 ^ k : Nat) : Int) - 1 - st (2 * 2 ^ k - 2) ∧
      ((2 ^ k : Nat) : Int) - 1 - st (2 * 2 ^ k - 2) ≤ ((k + 1 : Nat) : Int)) := by
  let K := 2 ^ k
  have hgeK' : (K : Int) ≤ st (2 * K) := hgeK
  have hhi0' : st (2 * K) ≤ (K : Int) + ((9 * k / 5 : Nat) : Int) := hhi0
  have hst_step' : ∀ t, t < 2 * K → st t = signedStep K e (t + 1) (st (t + 1)) := hst_step
  have hk_lt_K : 2 * k < K := by
    have := lin_le_pow_from 2 2 10 (by decide) (by decide) k (by omega)
    change 2 * k < 2 ^ k; omega
  have htd0 : s2 (2 * K - 1) + s2 0 = 1 + k := by
    have heq_t : 2 * K - 1 = 1 * 2 ^ k + (2 ^ k - 1 - 0) := by
      rw [Nat.one_mul]; change 2 * K - 1 = K + (K - 1 - 0); omega
    rw [heq_t]; exact time_digit 1 k 0 s2_one (Nat.two_pow_pos k)
  have hz1_eq : st (2 * K - 1) - K =
      (st (2 * K) - K) + (s2 (st (2 * K) - K).toNat : Int) - k := by
    have hs := hst_step' (2 * K - 1) (by omega)
    rw [show 2 * K - 1 + 1 = 2 * K by omega] at hs
    have hab := above_identity k e (2 * K) 0 (st (2 * K) - K) htd0 (by omega) (by omega)
    rw [show ((2 ^ k : Nat) : Int) + (st (2 * K) - K) = st (2 * K) by change (K : Int) + _ = _; omega, s2_zero] at hab
    rw [hs]; change signedStep K e _ _ - (K : Int) = _ at hab; omega
  have hsz0 : s2 (st (2 * K) - K).toNat ≤ p := s2_le_of_lt_pow p _ (by omega)
  by_cases h1neg : st (2 * K - 1) < (K : Int)
  · left; exact ⟨by change 0 ≤ (K : Int) - 1 - st (2 * K - 1); omega,
      by change (K : Int) - 1 - st (2 * K - 1) ≤ _; omega⟩
  · have htd1 : s2 (2 * K - 2) + s2 1 = 1 + k := by
      have heq_t : 2 * K - 2 = 1 * 2 ^ k + (2 ^ k - 1 - 1) := by
        rw [Nat.one_mul]; change 2 * K - 2 = K + (K - 1 - 1); omega
      rw [heq_t]; exact time_digit 1 k 1 s2_one (by omega)
    have hz2_eq : st (2 * K - 2) - K =
        (st (2 * K - 1) - K) + (s2 (st (2 * K - 1) - K).toNat : Int) - k + 1 := by
      have hs := hst_step' (2 * K - 2) (by omega)
      rw [show 2 * K - 2 + 1 = 2 * K - 1 by omega] at hs
      have hab := above_identity k e (2 * K - 1) 1 (st (2 * K - 1) - K) htd1 (by omega) (by omega)
      rw [show ((2 ^ k : Nat) : Int) + (st (2 * K - 1) - K) = st (2 * K - 1) by change (K : Int) + _ = _; omega, s2_one] at hab
      rw [hs]; change signedStep K e _ _ - (K : Int) = _ at hab; omega
    have hsz1 : s2 (st (2 * K - 1) - K).toNat ≤ p := s2_le_of_lt_pow p _ (by omega)
    right; exact ⟨by change 0 ≤ (K : Int) - 1 - st (2 * K - 2); omega,
      by change (K : Int) - 1 - st (2 * K - 2) ≤ _; omega⟩

/-! ## Main step theorem: `signed_window` -/

theorem signed_window (r e : Nat) (he : e ≤ 1) (y : Int)
    (hy1 : -(((8 * Ktow (r + 1)) ^ 10 : Nat) : Int) ≤ y)
    (hy2 : y ≤ ((20 * Ktow (r + 1) : Nat) : Int)) :
    ∃ z : Int,
      signedSeg (Ktow (r + 1)) e (2 ^ Ktow r + 2 ^ (Ktow r / 2))
          (2 ^ (Ktow (r + 1) / 2) - (2 ^ Ktow r + 2 ^ (Ktow r / 2))) y =
        ((Ktow (r + 1) : Nat) : Int) + z ∧
      -(((8 * Ktow r) ^ 10 : Nat) : Int) ≤ z ∧ z ≤ ((20 * Ktow r : Nat) : Int) := by
  let D := Ktow r
  let k := D + 1
  let K := 2 ^ k
  have hD : 1024 ≤ D := Ktow_ge r
  have hk : 1025 ≤ k := by omega
  have hK_eq : Ktow (r + 1) = K := rfl
  have hK2 : K = 2 * (K / 2) := by
    have := pow2_pred (show 1 ≤ k by omega); change 2 ^ k = _; omega
  have hK_half : K / 2 = 2 ^ D := by
    change 2 ^ (D + 1) / 2 = 2 ^ D; rw [Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
  have hK8 : K = 8 * (K / 8) := by
    have h1 := pow2_pred (show 1 ≤ k by omega)
    have h2 : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by rw [pow2_pred (show 1 ≤ k - 1 by omega), show k - 1 - 1 = k - 2 by omega]
    have h3 : 2 ^ (k - 2) = 2 * 2 ^ (k - 3) := by rw [pow2_pred (show 1 ≤ k - 2 by omega), show k - 2 - 1 = k - 3 by omega]
    change 2 ^ k = _; omega
  have hk_lt_K : 2 * k < K := by
    have := lin_le_pow_from 2 2 10 (by decide) (by decide) k (by omega)
    change 2 * k < 2 ^ k; omega
  have h10k_lt_K : 10 * k < K := by
    have := lin_le_pow_from 10 10 10 (by decide) (by decide) k (by omega)
    change 10 * k < 2 ^ k; omega
  let lo0 := 2 ^ (K / 2) - 2 ^ (K / 8)
  let st : Nat → Int := fun t => signedSeg K e t (2 ^ (K / 2) - t) y
  have h3K_le : 3 * K + 1 ≤ lo0 := by
    have h1 : 2 ^ (K / 8) + 2 ^ (K / 8) ≤ 2 ^ (K / 2) := by
      have := pow2_mono (show K / 8 + 1 ≤ K / 2 by omega)
      rw [Nat.pow_succ] at this; omega
    have h2 : 3 * K + 1 ≤ 2 ^ (K / 8) := by
      have h4 : 4 * K ≤ 2 ^ (k + 2) := by rw [Nat.pow_add]; omega
      have h5 : 2 ^ (k + 2) ≤ 2 ^ (K / 8) := by
        apply pow2_mono
        have := lin_le_pow_from 8 24 10 (by decide) (by decide) k (by omega)
        omega
      omega
    omega
  have hlo0_le : lo0 ≤ 2 ^ (K / 2) := Nat.sub_le _ _
  have hst_eq : ∀ t, t ≤ lo0 → st t = signedSeg K e t (lo0 - t) (st lo0) := by
    intro t ht
    show signedSeg K e t (2 ^ (K / 2) - t) y = signedSeg K e t (lo0 - t) (signedSeg K e lo0 (2 ^ (K / 2) - lo0) y)
    have hsp : 2 ^ (K / 2) - t = (lo0 - t) + (2 ^ (K / 2) - lo0) := by omega
    rw [hsp, signedSeg_split, show t + (lo0 - t) = lo0 by omega]
  have hst_step : ∀ t, t < lo0 → st t = signedStep K e (t + 1) (st (t + 1)) := by
    intro t ht
    rw [hst_eq t (by omega), hst_eq (t + 1) (by omega),
        show lo0 - t = (lo0 - (t + 1)) + 1 by omega, signedSeg_step_last]
  -- Initial reduction
  have hinit : -((K / 2 : Nat) : Int) ≤ st lo0 ∧ st lo0 < (K : Int) := by
    have hU : 2 ^ (K / 2) - lo0 = 2 ^ (K / 8) := by
      have := pow2_mono (show K / 8 ≤ K / 2 by omega); omega
    show -((K / 2 : Nat) : Int) ≤ signedSeg K e lo0 (2 ^ (K / 2) - lo0) y ∧
      signedSeg K e lo0 (2 ^ (K / 2) - lo0) y < (K : Int)
    rw [hU]
    exact init_reduction k e (by omega) he y hy1 hy2
  -- Phase A: lower bound `-K/2` and upper bound `K + 9k/5` on `[K, lo0]`
  have hlo_half : ∀ t, t ≤ lo0 → -((K / 2 : Nat) : Int) ≤ st t := by
    intro t ht; rw [hst_eq t ht]
    exact signedSeg_lower_half k e (by omega) he (lo0 - t) t (st lo0)
      (by change t + (lo0 - t) ≤ 2 ^ (K / 2); omega) hinit.1
  have hspec := special0 r
  have hGM : G (9 * k / 5) + 1 ≤ k + k := by
    obtain ⟨d, hd, hDd⟩ := Ktow_pow r
    have hDk : D = 2 ^ d := hDd
    have hlin := lin_le_pow d (by omega)
    have hd1 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; omega
    have := G_le_add (9 * k / 5) (d + 1) (by omega)
    omega
  have hhi_all : ∀ t, K ≤ t → t ≤ lo0 → st t ≤ (K : Int) + ((9 * k / 5 : Nat) : Int) := by
    let Y : Nat → Nat := fun j => max k (st (lo0 - j) - (K : Int)).toNat
    have hY := rev_top k hspec.1 hGM lo0 K (Nat.le_refl _) Y
      (by simp only [Y, Nat.sub_zero]; omega)
      (fun j hj hMj => by
        have hlt_j : lo0 - j - 1 < 2 ^ (K / 2) := by omega
        have hs := hst_step (lo0 - j - 1) (by omega)
        rw [show lo0 - j - 1 + 1 = lo0 - j by omega] at hs
        have hlo_p := hlo_half (lo0 - j) (by omega)
        have hst_j := s2_le_of_lt_pow (K / 2) (lo0 - j - 1) hlt_j
        simp only [Y] at hMj ⊢
        rw [show lo0 - (j + 1) = lo0 - j - 1 by omega, hs]
        unfold signedStep revStep
        rw [show lo0 - 1 - j = lo0 - j - 1 by omega]
        by_cases hneg : st (lo0 - j) < 0
        · rw [if_neg (by omega)]; omega
        · rw [if_pos (by omega)]
          by_cases hK : st (lo0 - j) < (K : Int)
          · have := s2_le_of_lt_pow k (st (lo0 - j)).toNat (by omega); omega
          · let x := (st (lo0 - j) - (K : Int)).toNat
            have hx_lt : x < K := by omega
            have hse : s2 (st (lo0 - j)).toNat = 1 + s2 x := by
              rw [show (st (lo0 - j)).toNat = 2 ^ k + x by change _ = K + x; omega]
              exact s2_add_pow k x hx_lt
            have hG : x + s2 x ≤ G x := by
              have := step_le_G (Nat.le_refl x); unfold step at this; exact this
            have hGm : G x ≤ G (max k x) := G_mono (by omega)
            change max k (st (lo0 - j) + (s2 (st (lo0 - j)).toNat : Int) - (s2 (lo0 - j - 1) : Int) - (K : Int)).toNat ≤
              (max (k : Int) ((G (max k x) : Int) + 1 - (s2 (lo0 - j - 1) : Int))).toNat
            rw [hse]; omega)
    intro t hKt ht
    have := hY (lo0 - t) (by omega)
    simp only [Y, show lo0 - (lo0 - t) = t by omega] at this
    omega
  -- Tight lower bound `-k - 2 ≤ st t` on `[K, 3*K]`
  have hlo_tight : ∀ t, t ≤ 3 * K → -((k + 2 : Nat) : Int) ≤ st t := by
    have h4K : 3 * K < 2 ^ (k + 2) := by
      have : 2 ^ (k + 2) = 4 * K := by rw [Nat.pow_add]; omega
      omega
    have hstep_lb : ∀ t, t ≤ 3 * K → -((K / 2 : Nat) : Int) ≤ st (t + 1) →
        -((k + 2 : Nat) : Int) ≤ st t := by
      intro t ht hp
      have hs := hst_step t (by omega)
      rw [hs]; unfold signedStep
      have hst_t := s2_le_of_lt_pow (k + 2) t (by omega)
      have hst_te : s2 (t + e) ≤ k + 2 := by
        rcases Nat.lt_or_ge (t + e) (2 ^ (k + 2)) with h | h
        · exact s2_le_of_lt_pow (k + 2) _ h
        · have : 2 ^ (k + 2) = 4 * K := by rw [Nat.pow_add]; omega
          omega
      by_cases hneg : st (t + 1) < 0
      · have := s2_le_of_lt_pow k (-1 - st (t + 1)).toNat (by omega)
        rw [if_neg (by omega), Nat.add_sub_cancel]; omega
      · rw [if_pos (by omega), Nat.add_sub_cancel]; omega
    intro t ht; exact hstep_lb t ht (hlo_half (t + 1) (by omega))
  -- At any `t` with `s2 t = 1` (i.e. `t = 2K` or `t = K`), `st t ≥ -1`
  have hend_neg : ∀ t, t ≤ 3 * K → s2 t = 1 → -1 ≤ st t := by
    intro t ht hst1
    have hs := hst_step t (by omega)
    rw [hs]; unfold signedStep
    have hprev := hlo_half (t + 1) (by omega)
    have hste : s2 (t + e) ≤ k + 2 := by
      have h4 : 2 ^ (k + 2) = 4 * K := by rw [Nat.pow_add]; omega
      exact s2_le_of_lt_pow (k + 2) (t + e) (by omega)
    by_cases hneg : st (t + 1) < 0
    · have := s2_le_of_lt_pow k (-1 - st (t + 1)).toNat (by omega)
      rw [if_neg (by omega), Nat.add_sub_cancel]; omega
    · rw [if_pos (by omega), Nat.add_sub_cancel, hst1]; omega
  -- Shared parameters `p, H = 2^p, j0`
  have hdp := descent_params k hk
  let p := Nat.log2 (4 * k - 1) + 1
  let j0 := k - (Nat.log2 (8 * (k + 1)) + 1)
  have hp_ge13 : 13 ≤ p := hdp.1
  have hH_lo : 4 * k ≤ 2 ^ p := hdp.2.1
  have hH_hi : 2 ^ p < 8 * k := hdp.2.2.1
  have hj0_p : 6 * p + 3 ≤ j0 := hdp.2.2.2.1
  have hj0_k : j0 ≤ k - 2 := hdp.2.2.2.2.1
  have hj0_div : 2 ^ j0 ≤ K / (8 * (k + 1)) := hdp.2.2.2.2.2.1
  have hH9_lt : (2 ^ p) ^ 9 < K := hdp.2.2.2.2.2.2.1
  have hH9_D : (2 ^ p) ^ 9 + 1 ≤ (8 * D) ^ 10 := hdp.2.2.2.2.2.2.2.1
  have h12k_D : 12 * k ≤ 20 * D := hdp.2.2.2.2.2.2.2.2.1
  have hp_small : 2 * p + 4 < k / 5 := hdp.2.2.2.2.2.2.2.2.2
  have hH3_lt : (2 ^ p) ^ 3 < K := by
    have : (2 ^ p) ^ 3 ≤ (2 ^ p) ^ 9 := Nat.pow_le_pow_right (Nat.two_pow_pos p) (by decide)
    omega
  have hH_lt : 2 ^ p < K := by omega
  -- Shared reset / reentry bound for `V c n := K - 1 - st ((c+1)*K - n)` with `c ∈ {1, 2}`
  have hrules : ∀ c, (c = 1 ∨ c = 2) →
      let V : Nat → Int := fun n => (K : Int) - 1 - st ((c + 1) * K - n)
      (∀ n, n < K → 0 ≤ V n → V n < (K : Int) → V (n + 1) = diagStep n (V n)) ∧
      (∀ n, n < K → (V n < 0 ∨ (K : Int) ≤ V n) → 0 ≤ V (n + 1) → V (n + 1) ≤ ((2 ^ p : Nat) : Int)) ∧
      (∀ n, n < K → V n < (K : Int) → V (n + 1) ≤ V n + ((k + 1 : Nat) : Int)) := by
    intro c hc V
    have hc_s2 : s2 c = 1 := by rcases hc with rfl | rfl; exact s2_one; exact s2_two
    have htd : ∀ n, n < K → s2 ((c + 1) * K - n - 1) + s2 n = 1 + k := by
      intro n hn
      have : (c + 1) * K - n - 1 = c * 2 ^ k + (2 ^ k - 1 - n) := by
        rw [Nat.add_mul, Nat.one_mul]; change c * K + K - n - 1 = c * K + (K - 1 - n); omega
      rw [this]; exact time_digit c k n hc_s2 hn
    refine ⟨?_, ?_, ?_⟩
    · intro n hn h0 hlt
      have hs := hst_step ((c + 1) * K - (n + 1)) (by rcases hc with rfl | rfl <;> omega)
      rw [show (c + 1) * K - (n + 1) + 1 = (c + 1) * K - n by rcases hc with rfl | rfl <;> omega] at hs
      change (K : Int) - 1 - st ((c + 1) * K - (n + 1)) = _
      rw [hs]
      exact inner_identity k e ((c + 1) * K - n) n _ (htd n hn)
        (by change 0 ≤ st ((c + 1) * K - n); change _ ≤ (K : Int) - 1 - st ((c + 1) * K - n) at h0; change (K : Int) - 1 - st ((c + 1) * K - n) < (K : Int) at hlt; omega)
        (by change st ((c + 1) * K - n) < (K : Int); change 0 ≤ (K : Int) - 1 - st ((c + 1) * K - n) at h0; omega)
    · intro n hn hout h0'
      have hs := hst_step ((c + 1) * K - (n + 1)) (by rcases hc with rfl | rfl <;> omega)
      rw [show (c + 1) * K - (n + 1) + 1 = (c + 1) * K - n by rcases hc with rfl | rfl <;> omega] at hs
      change (K : Int) - 1 - st ((c + 1) * K - (n + 1)) ≤ _
      rw [hs]
      rcases hout with hnegV | hgeV
      · have hhi_n := hhi_all ((c + 1) * K - n) (by rcases hc with rfl | rfl <;> omega) (by rcases hc with rfl | rfl <;> omega)
        have hV_def : V n = (K : Int) - 1 - st ((c + 1) * K - n) := rfl
        have hab := above_identity k e ((c + 1) * K - n) n (st ((c + 1) * K - n) - K) (htd n hn) (by omega) (by omega)
        rw [show ((2 ^ k : Nat) : Int) + (st ((c + 1) * K - n) - K) = st ((c + 1) * K - n) by change (K : Int) + _ = _; omega] at hab
        have hsn := s2_le_of_lt_pow k n hn
        change (K : Int) - 1 - signedStep K e ((c + 1) * K - n) (st ((c + 1) * K - n)) ≤ _
        change signedStep K e _ _ - (K : Int) = _ at hab
        omega
      · have hlo_n := hlo_tight ((c + 1) * K - n) (by rcases hc with rfl | rfl <;> omega)
        have hV_def : V n = (K : Int) - 1 - st ((c + 1) * K - n) := rfl
        have hres := reset_identity K e ((c + 1) * K - n) (st ((c + 1) * K - n)) (by omega)
        have hsw := s2_le_of_lt_pow k (-1 - st ((c + 1) * K - n)).toNat (by change _ < K; omega)
        have hste : s2 ((c + 1) * K - n - 1 + e) ≤ k + 2 := by
          have h4 : 2 ^ (k + 2) = 4 * K := by rw [Nat.pow_add]; omega
          exact s2_le_of_lt_pow (k + 2) _ (by rcases hc with rfl | rfl <;> omega)
        omega
    · intro n hn hlt
      have hs := hst_step ((c + 1) * K - (n + 1)) (by rcases hc with rfl | rfl <;> omega)
      rw [show (c + 1) * K - (n + 1) + 1 = (c + 1) * K - n by rcases hc with rfl | rfl <;> omega] at hs
      change (K : Int) - 1 - st ((c + 1) * K - (n + 1)) ≤ _
      rw [hs]
      have hV_def : V n = (K : Int) - 1 - st ((c + 1) * K - n) := rfl
      by_cases hnegV : V n < 0
      · have hhi_n := hhi_all ((c + 1) * K - n) (by rcases hc with rfl | rfl <;> omega) (by rcases hc with rfl | rfl <;> omega)
        have hab := above_identity k e ((c + 1) * K - n) n (st ((c + 1) * K - n) - K) (htd n hn) (by omega) (by omega)
        rw [show ((2 ^ k : Nat) : Int) + (st ((c + 1) * K - n) - K) = st ((c + 1) * K - n) by change (K : Int) + _ = _; omega] at hab
        have hsn := s2_le_of_lt_pow k n hn
        change (K : Int) - 1 - signedStep K e ((c + 1) * K - n) (st ((c + 1) * K - n)) ≤ _
        change signedStep K e _ _ - (K : Int) = _ at hab
        omega
      · have hin := inner_identity k e ((c + 1) * K - n) n _ (htd n hn)
          (by change 0 ≤ st ((c + 1) * K - n); change (K : Int) - 1 - st ((c + 1) * K - n) < (K : Int) at hlt; omega)
          (by change st ((c + 1) * K - n) < (K : Int); have hV0 : ¬ ((K : Int) - 1 - st ((c + 1) * K - n) < 0) := hnegV; omega)
        change (K : Int) - 1 - signedStep K e _ _ = _ at hin
        rw [hin]; unfold diagStep
        have hveq : (V n).toNat = ((2 ^ k : Nat) - 1 - (st ((c + 1) * K - n)).toNat) := by
          change ((K : Int) - 1 - st ((c + 1) * K - n)).toNat = _; omega
        have := s2_le_of_lt_pow k (V n).toNat (by change (V n).toNat < K; omega)
        rw [hveq] at this ⊢; omega
  -- Phase B (`t = 3K - n`, `0 ≤ n ≤ K`): at `t = 2K`, `0 ≤ V_B(K) ≤ 7K/8 ∨ st(2K) = -1 ∨ K ≤ st(2K)`
  let VB : Nat → Int := fun n => (K : Int) - 1 - st (3 * K - n)
  have hB_rules : (∀ n, n < K → 0 ≤ VB n → VB n < (K : Int) → VB (n + 1) = diagStep n (VB n)) ∧
      (∀ n, n < K → (VB n < 0 ∨ (K : Int) ≤ VB n) → 0 ≤ VB (n + 1) → VB (n + 1) ≤ ((2 ^ p : Nat) : Int)) ∧
      (∀ n, n < K → VB n < (K : Int) → VB (n + 1) ≤ VB n + ((k + 1 : Nat) : Int)) := hrules 2 (Or.inr rfl)
  have hB_end : (0 ≤ VB K ∧ 8 * VB K ≤ 7 * (K : Int)) ∨ st (2 * K) = -1 ∨ (K : Int) ≤ st (2 * K) := by
    by_cases hall : ∀ j, j ≤ K / 2 → 0 ≤ VB (K / 2 + j) ∧ VB (K / 2 + j) < (K : Int)
    · have aux : ∀ j, j ≤ K / 2 → VB (K / 2 + j) = diagRun (K / 2) j (VB (K / 2)) := by
        intro j; induction j with
        | zero => intro _; simp [diagRun]
        | succ j ih =>
          intro hj; have hp := ih (by omega); have hin := hall j (by omega)
          have hd : diagRun (K / 2) (j + 1) (VB (K / 2)) = diagStep (K / 2 + j) (diagRun (K / 2) j (VB (K / 2))) := by
            rw [diagRun_add]; rfl
          have hstep_b : VB ((K / 2 + j) + 1) = diagStep (K / 2 + j) (VB (K / 2 + j)) :=
            hB_rules.1 (K / 2 + j) (by omega) hin.1 hin.2
          rw [show K / 2 + (j + 1) = (K / 2 + j) + 1 by omega, hstep_b, hp, hd]
      have hcap := cap k (VB (K / 2)) (by omega) (fun j hj => by
        rw [← aux j hj]; exact hall j hj)
      rw [← aux (K / 2) (Nat.le_refl _), show K / 2 + K / 2 = K by omega] at hcap
      exact Or.inl ⟨by have h := (hall (K / 2) (Nat.le_refl _)).1; rw [show K / 2 + K / 2 = K by omega] at h; exact h, hcap⟩
    · -- There is some `m ∈ [K/2, K]` outside `[0, K)`. Find one with `VB m ∉ [0, K)`.
      have hex_out : ∃ m, K / 2 ≤ m ∧ m ≤ K ∧ (VB m < 0 ∨ (K : Int) ≤ VB m) :=
        Classical.byContradiction fun hno =>
          hall fun j hj => by
            by_cases h1 : 0 ≤ VB (K / 2 + j)
            · by_cases h2 : VB (K / 2 + j) < (K : Int)
              · exact ⟨h1, h2⟩
              · exact False.elim (hno ⟨K / 2 + j, by omega, by omega, Or.inr (by omega)⟩)
            · exact False.elim (hno ⟨K / 2 + j, by omega, by omega, Or.inl (by omega)⟩)
      obtain ⟨m0, hm0_lo, hm0_hi, hm0_out⟩ := hex_out
      have hVB_K : VB K = (K : Int) - 1 - st (2 * K) := by show (K : Int) - 1 - st (3 * K - K) = _; congr 2; omega
      by_cases hK_out : VB K < 0 ∨ (K : Int) ≤ VB K
      · rcases hK_out with hlt0 | hgeK
        · exact Or.inr (Or.inr (by omega))
        · have hneg1 := hend_neg (2 * K) (by omega) (by rw [show 2 * K = 2 ^ (k + 1) by rw [Nat.pow_succ]; omega, s2_pow])
          exact Or.inr (Or.inl (by omega))
      · -- Find first reentry `s ∈ (m0, K]` into `[0, K)`!
        have hfind : ∀ d n, K - n = d → m0 ≤ n → n < K → (VB n < 0 ∨ (K : Int) ≤ VB n) →
            ∃ s, n < s ∧ s ≤ K ∧ 0 ≤ VB s ∧ VB s ≤ ((2 ^ p : Nat) : Int) := by
          intro d; induction d with
          | zero => intro n hd _ hn2 _; omega
          | succ d ih =>
            intro n hd hn1 hn2 hno
            by_cases hin' : 0 ≤ VB (n + 1) ∧ VB (n + 1) < (K : Int)
            · exact ⟨n + 1, by omega, by omega, hin'.1, hB_rules.2.1 n (by omega) hno hin'.1⟩
            · have hlt_n1 : n + 1 < K := by
                rcases Nat.lt_or_eq_of_le (show n + 1 ≤ K by omega) with hlt | heq
                · exact hlt
                · rw [heq] at hin'; exact False.elim (hin' ⟨Classical.byContradiction fun h => hK_out (Or.inl (by omega)),
                    Classical.byContradiction fun h => hK_out (Or.inr (by omega))⟩)
              obtain ⟨s, hs1, hs2, hs3, hs4⟩ := ih (n + 1) (by omega) (by omega) hlt_n1 (by
                by_cases h0 : VB (n + 1) < 0
                · exact Or.inl h0
                · exact Or.inr (by omega))
              exact ⟨s, by omega, hs2, hs3, hs4⟩
        obtain ⟨s, hs_gt, hs_le, hs_0, hs_p⟩ := hfind (K - m0) m0 rfl (Nat.le_refl _) (by
          rcases Nat.lt_or_eq_of_le hm0_hi with h | h
          · exact h
          · subst h; exact absurd hm0_out hK_out) hm0_out
        have h8H_le : 8 * 2 ^ p ≤ 7 * K := by
          have := lin_le_pow_from 64 64 10 (by decide) (by decide) k (by omega)
          change 64 * k + 64 ≤ 2 ^ k at this; omega
        by_cases hsK : s = K
        · subst hsK; exact Or.inl ⟨hs_0, by omega⟩
        · have h2j0_le : 2 ^ j0 ≤ K / 2 := by
            have := pow2_mono (show j0 ≤ k - 1 by omega)
            rw [show K / 2 = 2 ^ (k - 1) by have := pow2_pred (show 1 ≤ k by omega); change 2 ^ k / 2 = _; omega]; exact this
          have hst := dyadic_stay k p j0 (by omega) hj0_p VB hB_rules.1 hB_rules.2.1
            ⟨s, by omega, by omega, hs_0, hs_p⟩
          rcases hst with h | h | h
          · exact absurd (Or.inl h) hK_out
          · exact absurd (Or.inr h) hK_out
          · change VB K ≤ ((2 ^ p : Nat) : Int) at h
            exact Or.inl ⟨Classical.byContradiction fun h0 => hK_out (Or.inl (Int.lt_of_not_ge h0)), by omega⟩
  -- Phase C (`t = 2K - n`, `0 ≤ n ≤ K`): at `t = K`, `st(K) = -1 ∨ K - 1 - H^3 ≤ st(K)`
  let VC : Nat → Int := fun n => (K : Int) - 1 - st (2 * K - n)
  have hC_rules : (∀ n, n < K → 0 ≤ VC n → VC n < (K : Int) → VC (n + 1) = diagStep n (VC n)) ∧
      (∀ n, n < K → (VC n < 0 ∨ (K : Int) ≤ VC n) → 0 ≤ VC (n + 1) → VC (n + 1) ≤ ((2 ^ p : Nat) : Int)) ∧
      (∀ n, n < K → VC n < (K : Int) → VC (n + 1) ≤ VC n + ((k + 1 : Nat) : Int)) := hrules 1 (Or.inl rfl)
  have hC_end : st K = -1 ∨ (K : Int) - 1 - ((2 ^ p) ^ 3 : Nat) ≤ st K := by
    have hVC_K : VC K = (K : Int) - 1 - st K := by show (K : Int) - 1 - st (2 * K - K) = _; congr 2; omega
    have hfinish_from_exit : ∀ m0, 2 ^ j0 ≤ m0 → m0 ≤ K → (VC m0 < 0 ∨ (K : Int) ≤ VC m0) →
        st K = -1 ∨ (K : Int) - 1 - ((2 ^ p) ^ 3 : Nat) ≤ st K := by
      intro m0 hm0_lo hm0_hi hm0_out
      by_cases hK_out : VC K < 0 ∨ (K : Int) ≤ VC K
      · rcases hK_out with hlt0 | hgeK
        · right; omega
        · have hneg1 := hend_neg K (by omega) (s2_pow k)
          left; omega
      · have hfind : ∀ d n, K - n = d → m0 ≤ n → n < K → (VC n < 0 ∨ (K : Int) ≤ VC n) →
            ∃ s, n < s ∧ s ≤ K ∧ 0 ≤ VC s ∧ VC s ≤ ((2 ^ p : Nat) : Int) := by
          intro d; induction d with
          | zero => intro n hd _ hn2 _; omega
          | succ d ih =>
            intro n hd hn1 hn2 hno
            by_cases hin' : 0 ≤ VC (n + 1) ∧ VC (n + 1) < (K : Int)
            · exact ⟨n + 1, by omega, by omega, hin'.1, hC_rules.2.1 n (by omega) hno hin'.1⟩
            · have hlt_n1 : n + 1 < K := by
                rcases Nat.lt_or_eq_of_le (show n + 1 ≤ K by omega) with hlt | heq
                · exact hlt
                · rw [heq] at hin'; exact False.elim (hin' ⟨Classical.byContradiction fun h => hK_out (Or.inl (by omega)),
                    Classical.byContradiction fun h => hK_out (Or.inr (by omega))⟩)
              obtain ⟨s, hs1, hs2, hs3, hs4⟩ := ih (n + 1) (by omega) (by omega) hlt_n1 (by
                by_cases h0 : VC (n + 1) < 0
                · exact Or.inl h0
                · exact Or.inr (by omega))
              exact ⟨s, by omega, hs2, hs3, hs4⟩
        obtain ⟨s, hs_gt, hs_le, hs_0, hs_p⟩ := hfind (K - m0) m0 rfl (Nat.le_refl _) (by
          rcases Nat.lt_or_eq_of_le hm0_hi with h | h
          · exact h
          · subst h; exact absurd hm0_out hK_out) hm0_out
        have hHp_le_H3 : 2 ^ p ≤ (2 ^ p) ^ 3 := by
          have h1 : 1 ≤ 2 ^ p := Nat.two_pow_pos p
          have h2 := Nat.mul_le_mul_left (2 ^ p) (Nat.mul_le_mul h1 h1)
          simpa [Nat.pow_succ, Nat.mul_assoc] using h2
        by_cases hsK : s = K
        · subst hsK; right; omega
        · have hst := dyadic_stay k p j0 (by omega) hj0_p VC hC_rules.1 hC_rules.2.1
            ⟨s, by omega, by omega, hs_0, hs_p⟩
          rcases hst with h | h | h
          · exact absurd (Or.inl h) hK_out
          · exact absurd (Or.inr h) hK_out
          · right; rw [hVC_K] at h; omega
    have hVC_step_growth : ∀ (a n : Nat), a + n ≤ K → (∀ j, a ≤ j → j < a + n → VC j < (K : Int)) →
        VC (a + n) ≤ VC a + ((k + 1) * n : Nat) := by
      intro a n; induction n with
      | zero => intro _ _; simp
      | succ n ih =>
        intro hn hpre
        have h1 := ih (by omega) (fun j h1 h2 => hpre j h1 (by omega))
        have h2 := hC_rules.2.2 (a + n) (by omega) (hpre (a + n) (by omega) (by omega))
        have hm : (k + 1) * (n + 1) = (k + 1) * n + (k + 1) := Nat.mul_succ _ _
        have hstep_g : VC (a + n + 1) ≤ VC a + (((k + 1) * n + (k + 1) : Nat) : Int) := by omega
        rw [show a + (n + 1) = a + n + 1 by omega, hm]; exact hstep_g
    have hreturn_to_exit : ∀ (a : Nat), a ≤ 56 → (a : Int) ≤ VC a → VC a < (K : Int) →
        8 * VC a ≤ 7 * (K : Int) →
        ∃ m0, 2 ^ j0 ≤ m0 ∧ m0 ≤ K ∧ (VC m0 < 0 ∨ (K : Int) ≤ VC m0) := by
      intro a ha56 hva hvb hcap
      have hK_gt : 56 < K := by omega
      obtain ⟨n, hn, hge, hpre⟩ := return_diag k a (VC a) (by omega) hva hvb (Or.inl ha56)
      have aux : ∀ j, j ≤ n → VC (a + j) = diagRun a j (VC a) := by
        intro j; induction j with
        | zero => intro _; simp [diagRun]
        | succ j ih =>
          intro hj; have hp := ih (by omega); have hin := hpre j (by omega)
          rw [← hp] at hin
          have hd : diagRun a (j + 1) (VC a) = diagStep (a + j) (diagRun a j (VC a)) := by
            rw [diagRun_add]; rfl
          have hsc : VC ((a + j) + 1) = diagStep (a + j) (VC (a + j)) :=
            hC_rules.1 (a + j) (by omega) hin.1 hin.2
          rw [show a + (j + 1) = (a + j) + 1 by omega, hsc, hp, hd]
      have hgrow := hVC_step_growth a n hn (fun j h1 h2 => by
        have := hpre (j - a) (by omega)
        rw [← aux (j - a) (by omega), show a + (j - a) = j by omega] at this; exact this.2)
      rw [aux n (Nat.le_refl _)] at hgrow
      have hge_K : K ≤ 8 * ((k + 1) * n) := by omega
      have hmul : 8 * (k + 1) * 2 ^ j0 ≤ K := by
        have h1 := Nat.div_mul_le_self K (8 * (k + 1))
        have h2 := Nat.mul_le_mul_left (8 * (k + 1)) hj0_div
        rw [Nat.mul_comm] at h1; omega
      have hn_ge : 2 ^ j0 ≤ n := by
        rcases Nat.lt_or_ge n (2 ^ j0) with h | h
        · have := Nat.mul_lt_mul_of_pos_left h (show 0 < 8 * (k + 1) by omega)
          rw [Nat.mul_assoc] at this; omega
        · exact h
      exact ⟨a + n, by omega, hn, Or.inr (by rw [aux n (Nat.le_refl _)]; exact hge)⟩
    have hVC_from_small : ∀ m, 1 ≤ m → m ≤ 2 → 0 ≤ VC m → VC m ≤ ((k + 1 : Nat) : Int) →
        st K = -1 ∨ (K : Int) - 1 - ((2 ^ p) ^ 3 : Nat) ≤ st K := by
      intro m hm1 hm2 h0m hkm
      have hsmall_cap : 8 * ((k + 1 : Nat) : Int) ≤ 7 * (K : Int) := by omega
      have h110_lt : 110 < K := by omega
      by_cases hge_m : (m : Int) ≤ VC m
      · obtain ⟨m0, h1, h2, h3⟩ := hreturn_to_exit m (by omega) hge_m (by omega) (by omega)
        exact hfinish_from_exit m0 h1 h2 h3
      · have hxm : (VC m).toNat < m := by omega
        obtain ⟨n, hn, hpre, hex⟩ := early_all m (VC m).toNat hm1 (by omega) hxm
        rw [show ((VC m).toNat : Int) = VC m by omega] at hpre hex
        have aux : ∀ j, j ≤ n → VC (m + j) = diagRun m j (VC m) := by
          intro j; induction j with
          | zero => intro _; simp [diagRun]
          | succ j ih =>
            intro hj; have hp := ih (by omega); have hin := hpre j (by omega)
            rw [← hp] at hin
            have hd : diagRun m (j + 1) (VC m) = diagStep (m + j) (diagRun m j (VC m)) := by
              rw [diagRun_add]; rfl
            have hsc : VC ((m + j) + 1) = diagStep (m + j) (VC (m + j)) :=
              hC_rules.1 (m + j) (by omega) hin.1 (by omega)
            rw [show m + (j + 1) = (m + j) + 1 by omega, hsc, hp, hd]
        rw [← aux n (Nat.le_refl _)] at hex
        rcases hex with ⟨hneg1, hneg2⟩ | ⟨hge', hlt56⟩
        · -- `VC (m+n) ∈ [-6, -1]`: next step lands in `[(m+n+1) + 16, k - 1]`!
          have hs_t := hst_step (2 * K - (m + n + 1)) (by omega)
          rw [show 2 * K - (m + n + 1) + 1 = 2 * K - (m + n) by omega] at hs_t
          have htd : s2 (2 * K - (m + n) - 1) + s2 (m + n) = 1 + k := by
            have heq_t : 2 * K - (m + n) - 1 = 1 * 2 ^ k + (2 ^ k - 1 - (m + n)) := by
              rw [Nat.one_mul]; change 2 * K - (m + n) - 1 = K + (K - 1 - (m + n)); omega
            rw [heq_t]; exact time_digit 1 k (m + n) s2_one (by omega)
          have hzb : 0 ≤ st (2 * K - (m + n)) - K ∧ st (2 * K - (m + n)) - K ≤ 5 := by
            change -6 ≤ (K : Int) - 1 - st (2 * K - (m + n)) at hneg1
            change (K : Int) - 1 - st (2 * K - (m + n)) < 0 at hneg2; omega
          have hab := above_identity k e (2 * K - (m + n)) (m + n) (st (2 * K - (m + n)) - K) htd hzb.1 (by omega)
          rw [show ((2 ^ k : Nat) : Int) + (st (2 * K - (m + n)) - K) = st (2 * K - (m + n)) by change (K : Int) + _ = _; omega] at hab
          have hs2_t : s2 (m + n) ≤ 7 := s2_le_of_lt_pow 7 (m + n) (by
            have : (2 : Nat) ^ 7 = 128 := by decide
            omega)
          have hs2_z : s2 (st (2 * K - (m + n)) - K).toNat ≤ 3 :=
            s2_le_of_lt_pow 3 _ (by
              have : (2 : Nat) ^ 3 = 8 := by decide
              omega)
          have hVC_next : ((m + n + 1 + 16 : Nat) : Int) ≤ VC (m + n + 1) ∧ VC (m + n + 1) ≤ (k : Int) := by
            change _ ≤ (K : Int) - 1 - st (2 * K - (m + n + 1)) ∧ (K : Int) - 1 - st (2 * K - (m + n + 1)) ≤ (k : Int)
            rw [hs_t]; change signedStep K e _ _ - (K : Int) = _ at hab; omega
          obtain ⟨n2, hn2, hge2, hpre2⟩ := return_diag k (m + n + 1) (VC (m + n + 1)) (by omega)
            (by omega) (by omega) (Or.inr hVC_next.1)
          have aux2 : ∀ j, j ≤ n2 → VC (m + n + 1 + j) = diagRun (m + n + 1) j (VC (m + n + 1)) := by
            intro j; induction j with
            | zero => intro _; simp [diagRun]
            | succ j ih =>
              intro hj; have hp := ih (by omega); have hin := hpre2 j (by omega)
              rw [← hp] at hin
              have hd : diagRun (m + n + 1) (j + 1) (VC (m + n + 1)) =
                  diagStep (m + n + 1 + j) (diagRun (m + n + 1) j (VC (m + n + 1))) := by
                rw [diagRun_add]; rfl
              have hsc : VC ((m + n + 1 + j) + 1) = diagStep (m + n + 1 + j) (VC (m + n + 1 + j)) :=
                hC_rules.1 (m + n + 1 + j) (by omega) hin.1 hin.2
              rw [show m + n + 1 + (j + 1) = (m + n + 1 + j) + 1 by omega, hsc, hp, hd]
          have hgrow2 := hVC_step_growth (m + n + 1) n2 hn2 (fun j h1 h2 => by
            have := hpre2 (j - (m + n + 1)) (by omega)
            rw [← aux2 (j - (m + n + 1)) (by omega), show m + n + 1 + (j - (m + n + 1)) = j by omega] at this
            exact this.2)
          rw [aux2 n2 (Nat.le_refl _)] at hgrow2
          have hmul : 8 * (k + 1) * 2 ^ j0 ≤ K := by
            have h1 := Nat.div_mul_le_self K (8 * (k + 1))
            have h2 := Nat.mul_le_mul_left (8 * (k + 1)) hj0_div
            rw [Nat.mul_comm] at h1; omega
          have hm0_ge : 2 ^ j0 ≤ m + n + 1 + n2 := by
            rcases Nat.lt_or_ge (m + n + 1 + n2) (2 ^ j0) with h | h
            · have := Nat.mul_le_mul_left (k + 1) (show n2 + 1 ≤ 2 ^ j0 by omega)
              rw [Nat.mul_succ] at this
              rw [Nat.mul_assoc] at hmul
              have h8k : (k + 1) * 2 ^ j0 ≤ K / 8 := by omega
              omega
            · exact h
          exact hfinish_from_exit (m + n + 1 + n2) hm0_ge hn2 (Or.inr (by rw [aux2 n2 (Nat.le_refl _)]; exact hge2))
        · have hVC_mn_le : VC (m + n) ≤ ((m + n : Nat) : Int) + ((k : Nat) : Int) := by
            cases n with
            | zero => simp only [Nat.add_zero] at *; omega
            | succ n' =>
              have hp := hpre n' (by omega)
              rw [← aux n' (by omega)] at hp
              have hlt' : VC (m + n') < (K : Int) := by omega
              have := hC_rules.2.2 (m + n') (by omega) hlt'
              rw [show m + (n' + 1) = m + n' + 1 by omega]; omega
          have hlt_mn : VC (m + n) < (K : Int) := by omega
          have hbound_mn : 8 * VC (m + n) ≤ 7 * (K : Int) := by omega
          obtain ⟨m0, h1, h2, h3⟩ := hreturn_to_exit (m + n) (by omega) hge' hlt_mn hbound_mn
          exact hfinish_from_exit m0 h1 h2 h3
    rcases hB_end with ⟨h0B, hcapB⟩ | hneg1 | hgeK
    · have hVC0 : VC 0 = VB K := by
        show (K : Int) - 1 - st (2 * K - 0) = (K : Int) - 1 - st (3 * K - K); congr 2; omega
      rw [← hVC0] at h0B hcapB
      obtain ⟨m0, h1, h2, h3⟩ := hreturn_to_exit 0 (by decide) h0B (by omega) hcapB
      exact hfinish_from_exit m0 h1 h2 h3
    · have hVC1 : 1 ≤ VC 1 ∧ VC 1 ≤ ((k + 1 : Nat) : Int) := by
        have hs := hst_step (2 * K - 1) (by omega)
        rw [show 2 * K - 1 + 1 = 2 * K by omega, hneg1] at hs
        have hs2_e : s2 (2 * K - 1 + e) ≤ k + 1 := by
          have h4 : 2 ^ (k + 1) = 2 * K := by rw [Nat.pow_succ]; omega
          rcases Nat.lt_or_ge (2 * K - 1 + e) (2 ^ (k + 1)) with h | h
          · exact s2_le_of_lt_pow (k + 1) _ h
          · rw [show 2 * K - 1 + e = 2 ^ (k + 1) by omega, s2_pow]; omega
        have hs2_lo : 1 ≤ s2 (2 * K - 1 + e) := by
          by_cases he0 : e = 0
          · rw [he0, Nat.add_zero]
            have := s2_compl (k + 1) 0 (by rw [Nat.pow_succ]; omega)
            rw [Nat.sub_zero, s2_zero, Nat.add_zero] at this
            rw [show 2 * K - 1 = 2 ^ (k + 1) - 1 by rw [Nat.pow_succ]; omega, this]; omega
          · rw [show e = 1 by omega, show 2 * K - 1 + 1 = 2 * K by omega,
                show 2 * K = 2 ^ (k + 1) by rw [Nat.pow_succ]; omega, s2_pow]; omega
        have : VC 1 = (s2 (2 * K - 1 + e) : Int) := by
          change (K : Int) - 1 - st (2 * K - 1) = _
          rw [hs]; unfold signedStep; rw [if_neg (by decide)]
          simp only [show (-1 - (-1 : Int)).toNat = 0 by decide, s2_zero]; omega
        omega
      exact hVC_from_small 1 (Nat.le_refl _) (by decide) (by omega) hVC1.2
    · rcases phase_c_case3 k e p hk hH_lo hp_small st (fun t ht => hst_step t (by omega)) hgeK (hhi_all (2 * K) (by omega) (by omega)) with h1 | h2
      · exact hVC_from_small 1 (Nat.le_refl _) (by decide) h1.1 h1.2
      · exact hVC_from_small 2 (by decide) (Nat.le_refl _) h2.1 h2.2
  -- Phase D (`t = K - n`, `0 ≤ n ≤ K/2 - 2^(D/2)`): isolated in `phase_d`
  let lo_end := 2 ^ D + 2 ^ (D / 2)
  have hlo_end_le : lo_end ≤ K - 1 := by
    have h1 : 2 ^ (D / 2) + 1 ≤ 2 ^ D := by
      have h2 := pow2_mono (show D / 2 + 1 ≤ D by omega)
      rw [Nat.pow_succ] at h2
      have h3 := Nat.two_pow_pos (D / 2); omega
    have h2 : K = 2 * 2 ^ D := by rw [hK2, hK_half]
    omega
  have hlo_end_pos : 1 ≤ lo_end := Nat.le_add_right_of_le (Nat.two_pow_pos D)
  have hK_le_U : 2 ^ k ≤ 2 ^ (2 ^ k / 2) := by
    apply pow2_mono; change k ≤ K / 2; omega
  have hlo_top : 2 ^ (k - 1) < lo_end := by
    have : 2 ^ (k - 1) = 2 ^ D := rfl
    have := Nat.two_pow_pos (D / 2); omega
  have hfinal := phase_d k e p lo_end hk he hp_ge13 hH_lo hH9_lt (by omega) hspec.2 hlo_end_pos hlo_end_le hlo_top hK_le_U
    st (fun t ht => hst_step t (by omega)) (hhi_all K (Nat.le_refl _) (by omega)) hC_end
  have hseg_eq : signedSeg (Ktow (r + 1)) e (2 ^ Ktow r + 2 ^ (Ktow r / 2))
      (2 ^ (Ktow (r + 1) / 2) - (2 ^ Ktow r + 2 ^ (Ktow r / 2))) y = st lo_end := by
    show signedSeg K e lo_end (2 ^ (K / 2) - lo_end) y = signedSeg K e lo_end (2 ^ (K / 2) - lo_end) y; rfl
  refine ⟨st lo_end - K, ?_, ?_, ?_⟩
  · rw [hseg_eq, hK_eq]; omega
  · change -(((8 * D) ^ 10 : Nat) : Int) ≤ st lo_end - (K : Int)
    change -1 - (((2 ^ p) ^ 9 : Nat) : Int) ≤ st lo_end - (K : Int) ∧ st lo_end - (K : Int) ≤ ((12 * k : Nat) : Int) at hfinal
    omega
  · change st lo_end - (K : Int) ≤ ((20 * D : Nat) : Int)
    change -1 - (((2 ^ p) ^ 9 : Nat) : Int) ≤ st lo_end - (K : Int) ∧ st lo_end - (K : Int) ≤ ((12 * k : Nat) : Int) at hfinal
    omega

end Cand
end DR

/-
  Digest 1 — Lemma 3 (`asc`), contiguous reverse comparison segments,
  and the Section 2 "late starts" lemmas (used by Lemma 5, Proposition 7, and §5).
-/
import Tables

namespace DR
namespace Cand

/-! ## Contiguous segment domination for the reverse process (Section 2) -/

theorem runW_step_at (b : Int) (H n k Y : Nat) :
    runW b H n (k + 1) Y = cmpStep b H (2 ^ n - 1 - k) (runW b H n k Y) := rfl

theorem rev_seg_bound {b : Int} {H M : Nat} (hB : RevBound b H M) (n k0 : Nat)
    (Y : Nat → Nat) (h0 : Y 0 ≤ H)
    (hstep : ∀ t, k0 + t < 2 ^ n → Y (t + 1) ≤ cmpStep b H (2 ^ n - 1 - (k0 + t)) (Y t)) :
    ∀ t, k0 + t ≤ 2 ^ n → Y t ≤ runW b H n (k0 + t) H ∧ Y t ≤ M := by
  have key : ∀ t, k0 + t ≤ 2 ^ n → Y t ≤ runW b H n (k0 + t) H := by
    intro t; induction t with
    | zero => intro _; simp only [Nat.add_zero]; exact Nat.le_trans h0 (runW_ge b H n k0 H (Nat.le_refl H))
    | succ t ih =>
      intro ht; rw [show k0 + (t + 1) = (k0 + t) + 1 by omega, runW_step_at]
      exact Nat.le_trans (hstep t (by omega)) (cmpStep_mono (Int.le_refl b) (Nat.le_refl H) (ih (by omega)))
  intro t ht; exact ⟨key t ht, Nat.le_trans (key t ht) (hB n (k0 + t) ht)⟩

/-- Reverse domination on a *decreasing* clock `t = t0, t0 - 1, ..., t0 - m + 1` (using `s2 (t - 1)`). -/
theorem rev_dec_bound {b : Int} {H M : Nat} (hB : RevBound b H M) (n t0 : Nat) (ht0 : t0 ≤ 2 ^ n)
    (Y : Nat → Nat) (h0 : Y 0 ≤ H)
    (hstep : ∀ j, j < t0 → Y (j + 1) ≤ cmpStep b H (t0 - 1 - j) (Y j)) :
    ∀ j, j ≤ t0 → Y j ≤ M := fun j hj =>
  (rev_seg_bound hB n (2 ^ n - t0) Y h0 (fun t ht => by
    rw [show 2 ^ n - 1 - (2 ^ n - t0 + t) = t0 - 1 - t by omega]; exact hstep t (by omega))
    j (by omega)).2

/-! ## Lemma 3 (`asc`) -/

theorem asc_step (p p' : Nat) (hp : 16 ≤ p) (h2 : 2 ≤ p')
    (h3 : 3 * p < 2 ^ p') (h7 : 7 * p' + 4 ≤ 3 * p)
    (IH : ∀ i, ascRun (2 ^ p') i ≤ (2 ^ p') ^ 3) : ∀ i, ascRun (2 ^ p) i ≤ (2 ^ p) ^ 3 := by
  have hL : (2 ^ p') ^ 3 = 2 ^ (3 * p') := by rw [← Nat.pow_mul, Nat.mul_comm]
  have hH3 : (2 ^ p) ^ 3 = 2 ^ (3 * p) := by rw [← Nat.pow_mul, Nat.mul_comm]
  rw [hL] at IH; rw [hH3]
  have hP2 := pow2_pred (show 1 ≤ 3 * p by omega)
  have hP1 : 2 ^ (3 * p - 1) = 2 * 2 ^ (3 * p - 2) := by
    rw [pow2_pred (show 1 ≤ 3 * p - 1 by omega), show 3 * p - 1 - 1 = 3 * p - 2 by omega]
  have hHle := pow2_mono (show p ≤ 3 * p - 2 by omega)
  have hpos := Nat.two_pow_pos (3 * p - 2)
  have hLle := pow2_mono (show 3 * p' ≤ 3 * p - 2 by omega)
  have hpp' := pow2_mono (show p' ≤ 3 * p' by omega)
  have hL1 : 2 ^ (3 * p' + 1) = 2 * 2 ^ (3 * p') := by rw [Nat.pow_succ]; omega
  have hJ : 3 * p * 2 ^ (6 * p' + 2) ≤ 2 ^ (3 * p - 2) := by
    have e : 2 ^ p' * 2 ^ (6 * p' + 2) = 2 ^ (7 * p' + 2) := by rw [← Nat.pow_add]; congr 1; omega
    have := Nat.mul_le_mul_right (2 ^ (6 * p' + 2)) (Nat.le_of_lt h3)
    have := pow2_mono (show 7 * p' + 2 ≤ 3 * p - 2 by omega); omega
  have first : ∀ i, 2 ^ p + 3 * p * i < 2 ^ (3 * p) → ascRun (2 ^ p) i ≤ 2 ^ p + 3 * p * i := by
    intro i; induction i with
    | zero => intro _; simp [ascRun]
    | succ i ih =>
      intro h; have e : 3 * p * (i + 1) = 3 * p * i + 3 * p := Nat.mul_succ _ _
      have := ih (by omega); have := G_le_add (ascRun (2 ^ p) i) (3 * p) (by omega)
      simp only [ascRun]; omega
  have ret : ∀ j, 6 * p' + 2 ≤ j → ascRun (2 ^ p') (2 ^ j) ≤ 2 ^ p' := by
    intro j hj; have hLj := pow2_mono (show 3 * p' ≤ j by omega)
    have key : ∀ m, m ≤ 2 ^ (3 * p') →
        ascRun (2 ^ p') (2 ^ j - 2 ^ (3 * p') + m) ≤ max (2 ^ p') (2 ^ (3 * p') - m) := by
      intro m; induction m with
      | zero => intro _; have := IH (2 ^ j - 2 ^ (3 * p')); simp only [Nat.add_zero]; omega
      | succ m ih =>
        intro hm; have hX := ih (by omega)
        rw [show 2 ^ j - 2 ^ (3 * p') + (m + 1) = (2 ^ j - 2 ^ (3 * p') + m) + 1 by omega]
        simp only [ascRun]
        have hw := s2_le_of_lt_pow (3 * p') (2 ^ (3 * p') - 1 - m) (by omega)
        have hc := s2_compl j (2 ^ (3 * p') - 1 - m) (by omega)
        rw [show 2 ^ j - 1 - (2 ^ (3 * p') - 1 - m) = 2 ^ j - 2 ^ (3 * p') + m by omega] at hc
        generalize ascRun (2 ^ p') (2 ^ j - 2 ^ (3 * p') + m) = X at hX ⊢
        have := G_le_add X (3 * p' + 1) (by omega); omega
    have := key (2 ^ (3 * p')) (Nat.le_refl _)
    rw [show 2 ^ j - 2 ^ (3 * p') + 2 ^ (3 * p') = 2 ^ j by omega] at this; omega
  have interval : ∀ j, 6 * p' + 2 ≤ j → ascRun (2 ^ p) (2 ^ j) ≤ 2 ^ (3 * p - 1) + 2 ^ p' →
      ∀ t, t ≤ 2 ^ j → ascRun (2 ^ p) (2 ^ j + t) ≤ 2 ^ (3 * p - 1) + ascRun (2 ^ p') t := by
    intro j hj h0 t; induction t with
    | zero => intro _; exact h0
    | succ t ih =>
      intro ht; have hZ := ih (by omega); have hX := IH t
      rw [← Nat.add_assoc]; simp only [ascRun]; rw [s2_add_pow j t (by omega)]
      generalize ascRun (2 ^ p) (2 ^ j + t) = Z at hZ ⊢
      generalize ascRun (2 ^ p') t = X at hZ hX ⊢
      have hGZ : G Z ≤ G (1 * 2 ^ (3 * p - 1) + X) := G_mono (by omega)
      rw [pivot 1 (3 * p - 1) X (Nat.le_refl 1) (by omega), Nat.one_mul, s2_pow] at hGZ
      have := G_pow_sub_one (3 * p - 1); omega
  have dbl : ∀ e, ascRun (2 ^ p) (2 ^ (6 * p' + 2 + e)) ≤ 2 ^ (3 * p - 1) + 2 ^ p' := by
    intro e; induction e with
    | zero => have := first (2 ^ (6 * p' + 2)) (by omega); simp only [Nat.add_zero]; omega
    | succ e ih =>
      have hj : 2 ^ (6 * p' + 2 + (e + 1)) = 2 ^ (6 * p' + 2 + e) + 2 ^ (6 * p' + 2 + e) := by
        rw [← Nat.add_assoc, Nat.pow_succ]; omega
      rw [hj]; have := interval _ (by omega) ih _ (Nat.le_refl _)
      have := ret (6 * p' + 2 + e) (by omega); omega
  intro i
  by_cases hi : i ≤ 2 ^ (6 * p' + 2)
  · have := Nat.mul_le_mul_left (3 * p) hi; have := first i (by omega); omega
  · have h1 := Nat.log2_self_le (show i ≠ 0 by intro h; rw [h] at hi; exact hi (Nat.zero_le _))
    have h2 := @Nat.lt_log2_self i; generalize Nat.log2 i = j at h1 h2
    have hj2 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ]; omega
    have hjJ : 6 * p' + 2 ≤ j := by
      rcases Nat.lt_or_ge j (6 * p' + 2) with h | h
      · have := pow2_mono (show j + 1 ≤ 6 * p' + 2 by omega); omega
      · exact h
    have h0 := dbl (j - (6 * p' + 2)); rw [show 6 * p' + 2 + (j - (6 * p' + 2)) = j by omega] at h0
    have := interval j hjJ h0 (i - 2 ^ j) (by omega)
    rw [show 2 ^ j + (i - 2 ^ j) = i by omega] at this
    have := IH (i - 2 ^ j); omega

theorem asc (p : Nat) (hp : 2 ≤ p) : ∀ i, ascRun (2 ^ p) i ≤ (2 ^ p) ^ 3 := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    by_cases h : p ≤ 15
    · exact asc_small p hp h
    · obtain ⟨p', h2, hpp, h3, h7⟩ := asc_params p (by omega)
      exact asc_step p p' (by omega) h2 h3 h7 (ih p' (by omega) h2)

/-! ## Endpoint and one-step-early returns for `ascRun` (late starts) -/

theorem ascRun_ge (H : Nat) : ∀ i, H ≤ ascRun H i
  | 0 => Nat.le_refl H
  | _ + 1 => by simp only [ascRun]; omega

/-- For `p ≥ 2` and `j ≥ 6p + 3`, `ascRun (2^p)` returns to its floor at clock `2^j - 1`
    (one step before the end of the interval) AND at clock `2^j`. -/
theorem asc_ret_early (p j : Nat) (hp : 2 ≤ p) (hj : 6 * p + 3 ≤ j) :
    ascRun (2 ^ p) (2 ^ j - 1) = 2 ^ p ∧ ascRun (2 ^ p) (2 ^ j) = 2 ^ p := by
  have hH3 : (2 ^ p) ^ 3 = 2 ^ (3 * p) := by rw [← Nat.pow_mul, Nat.mul_comm]
  have hbound : ∀ i, ascRun (2 ^ p) i ≤ 2 ^ (3 * p) := fun i => by rw [← hH3]; exact asc p hp i
  have hpos : 1 ≤ 2 ^ (3 * p) := Nat.two_pow_pos _
  have hLlt : 2 ^ (3 * p) + 1 ≤ 2 ^ j := by
    have := pow2_mono (show 3 * p + 1 ≤ j by omega)
    have : 2 ^ (3 * p + 1) = 2 * 2 ^ (3 * p) := by rw [Nat.pow_succ]; omega
    omega
  have hL1 : 2 ^ (3 * p + 1) = 2 * 2 ^ (3 * p) := by rw [Nat.pow_succ]; omega
  have hpp : 2 ^ p ≤ 2 ^ (3 * p) := pow2_mono (by omega)
  have key : ∀ m, m ≤ 2 ^ (3 * p) →
      ascRun (2 ^ p) (2 ^ j - 1 - 2 ^ (3 * p) + m) ≤ max (2 ^ p) (2 ^ (3 * p) - m) := by
    intro m; induction m with
    | zero => intro _; have := hbound (2 ^ j - 1 - 2 ^ (3 * p)); simp only [Nat.add_zero]; omega
    | succ m ih =>
      intro hm; have hX := ih (by omega)
      rw [show 2 ^ j - 1 - 2 ^ (3 * p) + (m + 1) = (2 ^ j - 1 - 2 ^ (3 * p) + m) + 1 by omega]
      simp only [ascRun]
      have hd : 1 ≤ 2 ^ (3 * p) - m ∧ 2 ^ (3 * p) - m ≤ 2 ^ (3 * p) := by omega
      have hsx : s2 (2 ^ (3 * p) - m) ≤ 3 * p := by
        rcases Nat.lt_or_ge (2 ^ (3 * p) - m) (2 ^ (3 * p)) with h | h
        · exact s2_le_of_lt_pow (3 * p) _ h
        · rw [show 2 ^ (3 * p) - m = 2 ^ (3 * p) by omega, s2_pow]; omega
      have hc := s2_compl j (2 ^ (3 * p) - m) (by omega)
      rw [show 2 ^ j - 1 - (2 ^ (3 * p) - m) = 2 ^ j - 1 - 2 ^ (3 * p) + m by omega] at hc
      generalize ascRun (2 ^ p) (2 ^ j - 1 - 2 ^ (3 * p) + m) = X at hX ⊢
      have := G_le_add X (3 * p + 1) (by omega); omega
  have he : ascRun (2 ^ p) (2 ^ j - 1) ≤ 2 ^ p := by
    have := key (2 ^ (3 * p)) (Nat.le_refl _)
    rw [show 2 ^ j - 1 - 2 ^ (3 * p) + 2 ^ (3 * p) = 2 ^ j - 1 by omega, Nat.sub_self] at this
    exact Nat.le_trans this (by exact Nat.max_le.mpr ⟨Nat.le_refl _, Nat.zero_le _⟩)
  have hret1 : ascRun (2 ^ p) (2 ^ j - 1) = 2 ^ p := Nat.le_antisymm he (ascRun_ge _ _)
  have hlast : ascRun (2 ^ p) (2 ^ j) ≤ 2 ^ p := by
    have e : 2 ^ j = (2 ^ j - 1) + 1 := by omega
    conv => lhs; rw [e]
    simp only [ascRun, hret1]
    have hG := G_le_add' (2 ^ p) p (Nat.le_refl _) (by omega)
    have hc := s2_compl j 0 (by omega)
    rw [s2_zero, Nat.sub_zero] at hc
    omega
  exact ⟨hret1, Nat.le_antisymm hlast (ascRun_ge _ _)⟩

/-- `FwdRet.double` iterated `e` times. -/
theorem FwdRet.lift {c : Int} {H M j j' : Nat} (h : FwdRet c H M j) (hle : j ≤ j') :
    FwdRet c H M j' := by
  obtain ⟨e, rfl⟩ : ∃ e, j' = j + e := ⟨j' - j, by omega⟩
  clear hle
  induction e with
  | zero => exact h
  | succ e ih => exact ih.double

/-- Uniform endpoint-return theorem for all `p ≥ 2` and `j ≥ J(p)`. -/
theorem fwd_ret_from (p j : Nat) (hp : 2 ≤ p)
    (hj : if p = 5 then 9 ≤ j else if p ≤ 15 then 21 ≤ j else 6 * p + 3 ≤ j) :
    FwdRet 0 (2 ^ p) ((2 ^ p) ^ 3) j := by
  by_cases h15 : p ≤ 15
  · obtain ⟨j0, hj0, hret⟩ := fwd_ret_small p hp h15
    apply hret.lift
    by_cases h5 : p = 5
    · simp only [if_pos h5] at hj hj0; omega
    · simp only [if_neg h5, if_pos h15] at hj; simp only [if_neg h5] at hj0; omega
  · simp only [if_neg (show p ≠ 5 by omega), if_neg h15] at hj
    refine ⟨fun k _ => by rw [← ascRun_eq]; exact asc p hp k, ?_⟩
    rw [← ascRun_eq]; exact (asc_ret_early p j hp hj).2

/-- **Late-start bound (arbitrary start `t0 ≤ 2^j`).**
    Any sequence `Y` starting with `Y 0 ≤ H` and obeying `Y (s+1) ≤ max(H, G(Y s) - s₂(t0 + s))`
    stays `≤ H^3` through `t0 + s = 2^j`, and satisfies `Y (2^j - t0) ≤ H`.
    When `j ≥ 6p + 3`, it also satisfies `Y (2^j - 1 - t0) ≤ H` (one step before the end). -/
theorem late_start_bound (p j t0 : Nat) (hp : 2 ≤ p)
    (Y : Nat → Nat) (h0 : Y 0 ≤ 2 ^ p)
    (hstep : ∀ s, t0 + s < 2 ^ j → Y (s + 1) ≤ max (2 ^ p) (G (Y s) - s2 (t0 + s))) :
    (∀ s, t0 + s ≤ 2 ^ j → Y s ≤ ascRun (2 ^ p) (t0 + s) ∧ Y s ≤ (2 ^ p) ^ 3) := by
  have key : ∀ s, t0 + s ≤ 2 ^ j → Y s ≤ ascRun (2 ^ p) (t0 + s) := by
    intro s; induction s with
    | zero => intro _; simp only [Nat.add_zero]; exact Nat.le_trans h0 (ascRun_ge _ _)
    | succ s ih =>
      intro hs; rw [show t0 + (s + 1) = (t0 + s) + 1 by omega]
      have := hstep s (by omega)
      have := G_mono (ih (by omega))
      simp only [ascRun]; omega
  intro s hs; exact ⟨key s hs, Nat.le_trans (key s hs) (asc p hp (t0 + s))⟩

theorem late_start_ret (p j t0 : Nat) (hp : 2 ≤ p) (ht0 : t0 ≤ 2 ^ j)
    (hj : if p = 5 then 9 ≤ j else if p ≤ 15 then 21 ≤ j else 6 * p + 3 ≤ j)
    (Y : Nat → Nat) (h0 : Y 0 ≤ 2 ^ p)
    (hstep : ∀ s, t0 + s < 2 ^ j → Y (s + 1) ≤ max (2 ^ p) (G (Y s) - s2 (t0 + s))) :
    (∀ s, t0 + s ≤ 2 ^ j → Y s ≤ (2 ^ p) ^ 3) ∧ Y (2 ^ j - t0) ≤ 2 ^ p := by
  have hb := late_start_bound p j t0 hp Y h0 hstep
  have hr := fwd_ret_from p j hp hj
  refine ⟨fun s hs => (hb s hs).2, ?_⟩
  have := (hb (2 ^ j - t0) (by omega)).1
  rw [show t0 + (2 ^ j - t0) = 2 ^ j by omega, ascRun_eq, hr.2] at this
  exact this

theorem late_start_early (p j t0 : Nat) (hp : 2 ≤ p) (ht0 : t0 < 2 ^ j) (hj : 6 * p + 3 ≤ j)
    (Y : Nat → Nat) (h0 : Y 0 ≤ 2 ^ p)
    (hstep : ∀ s, t0 + s < 2 ^ j - 1 → Y (s + 1) ≤ max (2 ^ p) (G (Y s) - s2 (t0 + s))) :
    (∀ s, t0 + s ≤ 2 ^ j - 1 → Y s ≤ (2 ^ p) ^ 3) ∧ Y (2 ^ j - 1 - t0) ≤ 2 ^ p := by
  have key : ∀ s, t0 + s ≤ 2 ^ j - 1 → Y s ≤ ascRun (2 ^ p) (t0 + s) := by
    intro s; induction s with
    | zero => intro _; simp only [Nat.add_zero]; exact Nat.le_trans h0 (ascRun_ge _ _)
    | succ s ih =>
      intro hs; rw [show t0 + (s + 1) = (t0 + s) + 1 by omega]
      have := hstep s (by omega)
      have := G_mono (ih (by omega))
      simp only [ascRun]; omega
  refine ⟨fun s hs => Nat.le_trans (key s hs) (asc p hp _), ?_⟩
  have := key (2 ^ j - 1 - t0) (by omega)
  rw [show t0 + (2 ^ j - 1 - t0) = 2 ^ j - 1 by omega, (asc_ret_early p j hp hj).1] at this
  exact this

end Cand
end DR

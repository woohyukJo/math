/-
  A096303, round 3, §§3–4: barriers on a decreasing clock and raising the coefficient.

  * `barrier`: for coefficient 0, a barrier `B` with `G(B) ≤ B + a`, `G(B − 1) ≤ B + 1`
    confines every block `i = q·2^a + j` with `q > 0`; only the last block is bounded by hand.
  * `rev_0_17 : R₀(17) ≤ 24`, `rev_0_36 : R₀(36) ≤ 61`, `rev_0_132 : R₀(132) ≤ 157`.
  * `rev_1_17 : R₁(17) ≤ 2048` (the high depths meet the floor within three updates).
  * `rev_1_132 : R₁(132) ≤ 2^34`, `rev_2_132 : R₂(132) ≤ 2^112` (one coefficient step each).
  * `G_pow_add_le` (eq. (1)): `G(2^a + z) ≤ 2^a + max(a − 1, 1 + G z)` for every `z`, hence
    `rev_dominate'` (pivot domination with no size condition on the excess) and
    `rev_mid : H ≤ 2^63 + 132 ⇒ R₁(H) ≤ 2^63 + 2^112`.
-/
import DRKernel

namespace DR
namespace Cand

/-! ## The suffix of a word -/

theorem runW_suffix (b : Int) (H n m : Nat) (hm : m ≤ n) :
    ∀ t Y, t ≤ 2 ^ m → runW b H n (2 ^ n - 2 ^ m + t) Y = runW b H m t (runW b H n (2 ^ n - 2 ^ m) Y) := by
  have hp := pow2_mono hm
  intro t
  induction t with
  | zero => intro Y _; rfl
  | succ t ih =>
    intro Y ht
    rw [← Nat.add_assoc]
    simp only [runW]
    rw [ih Y (by omega), show 2 ^ n - 1 - (2 ^ n - 2 ^ m + t) = 2 ^ m - 1 - t by omega]

/-! ## Eq. (1) -/

theorem s2_pow_add_le (a : Nat) : ∀ w, s2 (2 ^ a + w) ≤ 1 + s2 w := by
  induction a with
  | zero => intro w; have := s2_succ_le w; rw [Nat.pow_zero, Nat.add_comm 1 w]; omega
  | succ a ih =>
    intro w
    have h2 : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [Nat.pow_succ]; omega
    have hw : w = 2 * (w / 2) + w % 2 := by omega
    have e : 2 ^ (a + 1) + w = 2 * (2 ^ a + w / 2) + w % 2 := by omega
    rw [e, s2_bit _ _ (Nat.mod_lt _ (by decide))]
    conv => rhs; rw [hw, s2_bit _ _ (Nat.mod_lt _ (by decide))]
    have := ih (w / 2); omega

/-- **Eq. (1).** `G(2^a + z) ≤ 2^a + max(a − 1, 1 + G z)`, with no upper limit on `z`. -/
theorem G_pow_add_le (a z : Nat) : G (2 ^ a + z) ≤ 2 ^ a + max (a - 1) (1 + G z) := by
  apply G_le
  intro u hu
  rcases Nat.lt_or_ge u (2 ^ a) with h | h
  · have := step_le_G (show u ≤ 2 ^ a - 1 by omega)
    have := G_pow_sub_one a
    have := Nat.two_pow_pos a
    omega
  · obtain ⟨w, rfl⟩ : ∃ w, u = 2 ^ a + w := ⟨u - 2 ^ a, by omega⟩
    have h1 := s2_pow_add_le a w
    have h2 := step_le_G (show w ≤ z by omega)
    unfold step at h2 ⊢
    omega

/-- **Pivot domination, unrestricted.** As `rev_dominate`, using eq. (1) instead of the pivot
    identity, so the dominating process may exceed `2^a`. -/
theorem rev_dominate' (a F1 H2 B : Nat) (b1 b2 : Int) (hF : F1 ≤ 2 ^ a + H2)
    (ha : (a : Int) - 1 + b1 ≤ H2) (hb : 1 + b1 ≤ b2)
    (hB : RevBound b2 H2 B) : RevBound b1 F1 (2 ^ a + B) := by
  intro n k hk
  have key : ∀ k, k ≤ 2 ^ n → runW b1 F1 n k F1 ≤ 2 ^ a + runW b2 H2 n k H2 := by
    intro k
    induction k with
    | zero => intro _; show F1 ≤ 2 ^ a + H2; omega
    | succ k ih =>
      intro hk
      have hY := ih (by omega)
      simp only [runW]
      generalize runW b1 F1 n k F1 = Y at hY ⊢
      generalize runW b2 H2 n k H2 = X at hY ⊢
      have hGY : G Y ≤ G (2 ^ a + X) := G_mono hY
      have h1 := G_pow_add_le a X
      unfold revStep
      omega
  exact Nat.le_trans (key k hk) (by have := hB n k hk; omega)

/-! ## The barrier lemma (§3) -/

/-- One block `q = N − 1 − m ≥ 1` of the depth-`n` word, `2^n = N·2^a`: started `≤ B` it stays
    `≤ B`, is `≤ B − 1` strictly inside, and ends `≤ B`. -/
theorem barrier_block (H B a n N m : Nat) (ha : 1 ≤ a) (hHB : H + 1 ≤ B)
    (hGB : G B ≤ B + a) (hGB1 : G (B - 1) ≤ B + 1) (hN : 2 ^ n = N * 2 ^ a) (hm : m + 2 ≤ N)
    (h0 : runW 0 H n (m * 2 ^ a) H ≤ B) :
    ∀ t, t ≤ 2 ^ a → runW 0 H n (m * 2 ^ a + t) H ≤ B ∧
      (1 ≤ t → t < 2 ^ a → runW 0 H n (m * 2 ^ a + t) H ≤ B - 1) := by
  have hP2 : 2 ≤ 2 ^ a := by have := pow2_mono ha; simpa using this
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = N - 1 - m := ⟨_, rfl⟩
  have hQ1 : 1 ≤ Q := by omega
  have hQP : Q * 2 ^ a + m * 2 ^ a + 2 ^ a = N * 2 ^ a := by
    rw [hQ, ← Nat.add_mul, ← Nat.succ_mul]; congr 1; omega
  have hsQ := s2_pos Q hQ1
  intro t
  induction t with
  | zero => intro _; exact ⟨by simpa using h0, fun h => absurd h (by omega)⟩
  | succ t ih =>
    intro ht
    obtain ⟨ihB, ihB1⟩ := ih (by omega)
    have hclock : 2 ^ n - 1 - (m * 2 ^ a + t) = Q * 2 ^ a + (2 ^ a - 1 - t) := by omega
    have hs := s2_prefix Q a (2 ^ a - 1 - t) (by omega)
    have hc := s2_compl a t (by omega)
    rw [← Nat.add_assoc]
    simp only [runW]
    rw [hclock]
    generalize runW 0 H n (m * 2 ^ a + t) H = Y at ihB ihB1 ⊢
    unfold revStep
    rw [hs]
    rcases Nat.eq_zero_or_pos t with h0t | htp
    · subst h0t
      have hG : G Y ≤ G B := G_mono ihB
      rw [s2_zero] at hc
      constructor <;> intros <;> omega
    · have hY := ihB1 htp (by omega)
      have hG : G Y ≤ G (B - 1) := G_mono hY
      rcases Nat.lt_or_ge (t + 1) (2 ^ a) with hlt | hge
      · have hpos := s2_pos (2 ^ a - 1 - t) (by omega)
        constructor <;> intros <;> omega
      · have e : 2 ^ a - 1 - t = 0 := by omega
        rw [e, s2_zero]
        constructor <;> intros <;> omega

/-- **Barrier lemma (§3).** Coefficient 0, floor `H`, barrier `B ≥ H + 1` with
    `G(B) ≤ B + a`, `G(B − 1) ≤ B + 1`: only the last block `q = 0` needs a bound `M`. -/
theorem barrier (H B a M : Nat) (ha : 1 ≤ a) (hHB : H + 1 ≤ B)
    (hGB : G B ≤ B + a) (hGB1 : G (B - 1) ≤ B + 1) (hBM : B ≤ M)
    (hend : ∀ k, k ≤ 2 ^ a → runW 0 H a k B ≤ M) : RevBound 0 H M := by
  intro n k hk
  have hP := Nat.two_pow_pos a
  rcases Nat.lt_or_ge n a with hna | han
  · -- a short word is a suffix of the depth-`a` word
    have hpn := pow2_mono (Nat.le_of_lt hna)
    have e := runW_suffix 0 H a n (Nat.le_of_lt hna) k H hk
    have h1 := runW_mono H n (Int.le_refl 0) k (runW_ge 0 H a (2 ^ a - 2 ^ n) H (Nat.le_refl H))
    have h2 := runW_mono H a (Int.le_refl 0) (2 ^ a - 2 ^ n + k) (show H ≤ B by omega)
    have h3 := hend (2 ^ a - 2 ^ n + k) (by omega)
    rw [← e] at h1
    omega
  · obtain ⟨N, hN⟩ : ∃ N, 2 ^ n = N * 2 ^ a :=
      ⟨2 ^ (n - a), by rw [← Nat.pow_add]; congr 1; omega⟩
    have hN1 : 1 ≤ N := by
      rcases Nat.eq_zero_or_pos N with h | h
      · rw [h, Nat.zero_mul] at hN; have := Nat.two_pow_pos n; omega
      · exact h
    -- block boundaries
    have hbd : ∀ m, m + 1 ≤ N → runW 0 H n (m * 2 ^ a) H ≤ B := by
      intro m
      induction m with
      | zero => intro _; simp only [Nat.zero_mul]; show H ≤ B; omega
      | succ m ih =>
        intro hm
        have := (barrier_block H B a n N m ha hHB hGB hGB1 hN (by omega) (ih (by omega))
          (2 ^ a) (Nat.le_refl _)).1
        rwa [Nat.succ_mul]
    have hlast : 2 ^ n - 2 ^ a = (N - 1) * 2 ^ a := by rw [Nat.sub_mul, Nat.one_mul, hN]
    rcases Nat.lt_or_ge k ((N - 1) * 2 ^ a) with hkl | hkl
    · have hdm : k / 2 ^ a * 2 ^ a + k % 2 ^ a = k := by
        have := Nat.div_add_mod k (2 ^ a); rw [Nat.mul_comm] at this; exact this
      have hq : k / 2 ^ a < N - 1 := (Nat.div_lt_iff_lt_mul hP).mpr hkl
      have hr := Nat.mod_lt k hP
      have := (barrier_block H B a n N (k / 2 ^ a) ha hHB hGB hGB1 hN (by omega)
        (hbd _ (by omega)) (k % 2 ^ a) (by omega)).1
      rw [hdm] at this; omega
    · have hY := hbd (N - 1) (by omega)
      have e := runW_suffix 0 H n a han (k - (N - 1) * 2 ^ a) H (by omega)
      rw [hlast, show (N - 1) * 2 ^ a + (k - (N - 1) * 2 ^ a) = k by omega] at e
      rw [e]
      have h2 := runW_mono H a (Int.le_refl 0) (k - (N - 1) * 2 ^ a) hY
      have h3 := hend (k - (N - 1) * 2 ^ a) (by omega)
      omega

/-! ## Small floors -/

/-- `R₀(17) ≤ 24`: barrier 18, `a = 2`. -/
theorem rev_0_17 : RevBound 0 17 24 :=
  barrier 17 18 2 24 (by decide) (by decide) (Nat.le_of_eq (G_val 18 20 (by decide +kernel))) (Nat.le_of_eq (G_val 17 19 (by decide +kernel)))
    (by decide) (runWcAll_sound 0 17 2 18 24 4 (by decide +kernel))

/-- `R₀(36) ≤ 61`: barrier 37, `a = 3`. -/
theorem rev_0_36 : RevBound 0 36 61 :=
  barrier 36 37 3 61 (by decide) (by decide) (Nat.le_of_eq (G_val 37 40 (by decide +kernel))) (Nat.le_of_eq (G_val 36 38 (by decide +kernel)))
    (by decide) (runWcAll_sound 0 36 3 37 61 8 (by decide +kernel))

/-- `R₀(132) ≤ 157`: barrier 133, `a = 3`. -/
theorem rev_0_132 : RevBound 0 132 157 :=
  barrier 132 133 3 157 (by decide) (by decide) (Nat.le_of_eq (G_val 133 136 (by decide +kernel))) (Nat.le_of_eq (G_val 132 134 (by decide +kernel)))
    (by decide) (runWcAll_sound 0 132 3 133 157 8 (by decide +kernel))

/-! ## Raising the coefficient (§4) -/

/-- `rev_depth` with the high-depth descent supplied as a hypothesis. -/
theorem rev_depth_desc (b : Int) (H B0 n0 C : Nat)
    (hprev : RevBound (b - 1) H B0) (hB0C : B0 ≤ C)
    (hdesc : ∀ n Y, n0 ≤ n → H ≤ Y → Y ≤ B0 →
      ∃ k0, k0 ≤ 2 ^ n ∧ runW b H n k0 Y = H ∧ ∀ i, i ≤ k0 → runW b H n i Y ≤ C)
    (hsmall : ∀ n, n ≤ n0 → ∀ k, k ≤ 2 ^ n → runW b H n k H ≤ C) : RevBound b H C := by
  intro n
  induction n with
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
        obtain ⟨k0, hk0, hk0H, hk0le⟩ := hdesc n Y (by omega) hHY hY
        rcases Nat.lt_or_ge k0 k' with h2 | h2
        · have hlow : runW b H n k0 H = H := by
            have h1 := runW_ge b H n k0 H (Nat.le_refl H)
            have h2 := runW_mono H n (Int.le_refl b) k0 hHY
            omega
          have := runW_cont b H n k0 (hk0H.trans hlow.symm) (k' - k0)
          rw [show k0 + (k' - k0) = k' by omega] at this
          rw [this]
          exact ih k' (by omega)
        · exact hk0le k' h2
      · rw [runW_first b H n k H h]
        exact Nat.le_trans (hprev n k h) hB0C

/-- `R₁(17) ≤ 2048`. At depth `n ≥ 7` the first three costs `n, n − 1, n − 1` bring any start
    in `[17, 24]` to the floor; depths `≤ 7` add at most 13 per update. -/
theorem rev_1_17 : RevBound 1 17 2048 := by
  have h24 := G_val 24 27 (by decide +kernel)
  have h21 := G_val 21 24 (by decide +kernel)
  have h19 := G_val 19 22 (by decide +kernel)
  apply rev_depth_desc 1 17 24 7 2048 (by simpa using rev_0_17) (by decide)
  · intro n Y hn hHY hY
    have hp := pow2_mono (show 7 ≤ n by omega)
    have hp7 : (2 : Nat) ^ 7 = 128 := by decide
    have c0 := s2_compl n 0 (by omega)
    have c1 := s2_compl n 1 (by omega)
    have c2 := s2_compl n 2 (by omega)
    have s1 : s2 1 = 1 := s2_val 1 1 (by decide)
    have s2' : s2 2 = 1 := s2_val 2 1 (by decide)
    rw [s2_zero] at c0
    have y1 : runW 1 17 n 1 Y ≤ 21 := by
      simp only [runW]; unfold revStep
      have := G_mono hY; omega
    have y2 : runW 1 17 n 2 Y ≤ 19 := by
      show revStep 1 17 (2 ^ n - 1 - 1) (runW 1 17 n 1 Y) ≤ 19
      unfold revStep
      have := G_mono y1; omega
    have y3 : runW 1 17 n 3 Y ≤ 17 := by
      show revStep 1 17 (2 ^ n - 1 - 2) (runW 1 17 n 2 Y) ≤ 17
      unfold revStep
      have := G_mono y2; omega
    refine ⟨3, by omega, ?_, ?_⟩
    · have := runW_ge 1 17 n 3 Y hHY; omega
    · intro i hi
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
      · show Y ≤ 2048; omega
      · omega
      · omega
      · omega
  · intro n hn k hk
    have hk7 : k ≤ 128 := Nat.le_trans hk (by have := pow2_mono hn; simpa using this)
    have := rev_linear 1 17 n 11 (by decide) k (by
      have : (2 : Nat) ^ 11 = 2048 := by decide
      omega)
    omega

/-- `R₁(132) ≤ 2^34` from `R₀(132) ≤ 157 < 2^8`. -/
theorem rev_1_132 : RevBound 1 132 (2 ^ 34) := by
  apply rev_depth 1 132 8 17 (2 ^ 34) (by decide) (by decide) (by decide) (by decide)
    (by simpa using rev_0_132.mono (show 157 ≤ 2 ^ 8 by decide)) (pow2_mono (by decide))
  intro n hn k hk
  have hk' : k ≤ 2 ^ 17 := Nat.le_trans hk (pow2_mono hn)
  have e17 : (2 : Nat) ^ 17 = 131072 := by decide
  have e34 : (2 : Nat) ^ 34 = 17179869184 := by decide
  have := rev_linear 1 132 n 34 (by decide) k (by omega)
  omega

/-- `R₂(132) ≤ 2^112` from `R₁(132) ≤ 2^34`. -/
theorem rev_2_132 : RevBound 2 132 (2 ^ 112) := by
  apply rev_depth 2 132 34 56 (2 ^ 112) (by decide) (by decide) (by decide) (by decide)
    (by simpa using rev_1_132) (pow2_mono (by decide))
  intro n hn k hk
  have hk' : k ≤ 2 ^ 56 := Nat.le_trans hk (pow2_mono hn)
  have e56 : (2 : Nat) ^ 56 = 72057594037927936 := by decide
  have e112 : (2 : Nat) ^ 112 = 5192296858534827628530496329220096 := by decide
  have := rev_linear 2 132 n 112 (by decide) k (by omega)
  omega

/-- **Moderate floors.** `H ≤ 2^63 + 132` ⇒ `R₁(H) ≤ 2^63 + 2^112`. -/
theorem rev_mid (H : Nat) (hH : H ≤ 2 ^ 63 + 132) : RevBound 1 H (2 ^ 63 + 2 ^ 112) :=
  rev_dominate' 63 H 132 (2 ^ 112) 1 2 hH (by decide) (by decide) rev_2_132

end Cand
end DR

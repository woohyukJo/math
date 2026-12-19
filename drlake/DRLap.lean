/-
  A096303 appendix F.40: the ascending lap lemma.

  Inside the lap [J·2^m, (J+1)·2^m) the map F = T 0 acts on offsets as T (s₂ J).
  If J is odd with s₂ J = K, every river crossing J·2^m enters the lap at an offset
  ≤ m + K - 2, so a single BoxMerge K m certificate merges every river that crosses
  that height with the river of J·2^m.
-/
import DRPhase

namespace DR

/-- Crossing a height H when all steps below H are at most S. -/
theorem cross_gen (S H : Nat) (hS : ∀ z, z < H → s2 z ≤ S) :
    ∀ d x, H - x = d → 1 ≤ x → x < H → ∃ u, u + 1 ≤ S ∧ Reaches 0 x (H + u) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
  intro x hd hx hxH
  have hs := hS x hxH
  have hgt := T0_gt x hx
  by_cases hy : H ≤ T 0 x
  · refine ⟨T 0 x - H, ?_, ⟨1, ?_⟩⟩
    · unfold T at *; omega
    · simp only [iter]; unfold T at *; omega
  · obtain ⟨u, hu, hr⟩ := ih (H - T 0 x) (by omega) (T 0 x) rfl (by omega) (by omega)
    exact ⟨u, hu, reaches_trans ⟨1, rfl⟩ hr⟩

/-- Leaving the lap with prefix P: from P·2^m + y the F-orbit enters the next lap
    at an offset u with u + 1 ≤ m + s₂ P. -/
theorem lap_entry (m P : Nat) :
    ∀ d y, 2 ^ m - y = d → y < 2 ^ m → (1 ≤ s2 P ∨ 1 ≤ y) →
      ∃ u, u + 1 ≤ m + s2 P ∧ Reaches 0 (P * 2 ^ m + y) ((P + 1) * 2 ^ m + u) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
  intro y hd hy hpos
  have hs := s2_le_of_lt_pow m y hy
  have hs1 : 1 ≤ s2 y + s2 P := by
    rcases hpos with h | h
    · omega
    · have := s2_pos y h; omega
  have hstep : T 0 (P * 2 ^ m + y) = P * 2 ^ m + T (s2 P) y := by
    rw [T_prefix 0 P m y hy, Nat.zero_add]
  have hsucc : (P + 1) * 2 ^ m = P * 2 ^ m + 2 ^ m := Nat.succ_mul P (2 ^ m)
  by_cases hc : 2 ^ m ≤ T (s2 P) y
  · refine ⟨T (s2 P) y - 2 ^ m, ?_, ⟨1, ?_⟩⟩
    · unfold T at *; omega
    · simp only [iter]; rw [hstep, hsucc]; unfold T at *; omega
  · have hlt : T (s2 P) y < 2 ^ m := by omega
    have hgt : y < T (s2 P) y := by unfold T; omega
    obtain ⟨u, hu, hr⟩ := ih (2 ^ m - T (s2 P) y) (by omega) (T (s2 P) y) rfl hlt
      (Or.inr (by omega))
    exact ⟨u, hu, reaches_trans ⟨1, hstep⟩ hr⟩

theorem s2_pred_odd (J : Nat) (h : J % 2 = 1) : s2 (J - 1) + 1 = s2 J := by
  have e1 : J = 2 * (J / 2) + 1 := by omega
  have e2 : J - 1 = 2 * (J / 2) := by omega
  rw [e2, s2_even]
  conv => rhs; rw [e1]
  rw [s2_odd]

/-- **Ascending lap lemma (F.40.1).** If BoxMerge K m holds, J is odd with s₂ J = K,
    and all steps below J·2^m are at most 2^m, then every start n < J·2^m meets the
    river of J·2^m (inside the lap of J). -/
theorem lap_up (K m J : Nat) (hK : 2 ≤ K) (hb : BoxMerge K m) (hJ1 : J % 2 = 1)
    (hJs : s2 J = K) (hsmall : ∀ x, x < J * 2 ^ m → s2 x ≤ 2 ^ m)
    (n : Nat) (hn : 1 ≤ n) (hnJ : n < J * 2 ^ m) : Meet0 n (J * 2 ^ m) := by
  obtain ⟨_, _, hbox⟩ := hb
  have hpm := Nat.two_pow_pos m
  have hP := s2_pred_odd J hJ1
  have hJP : J - 1 + 1 = J := by omega
  have hsplit : J * 2 ^ m = (J - 1) * 2 ^ m + 2 ^ m := by
    conv => lhs; rw [← hJP]
    exact Nat.succ_mul (J - 1) (2 ^ m)
  -- reach the lap of J - 1
  have hreach : ∃ y, y < 2 ^ m ∧ Reaches 0 n ((J - 1) * 2 ^ m + y) := by
    by_cases hlow : (J - 1) * 2 ^ m ≤ n
    · exact ⟨n - (J - 1) * 2 ^ m, by omega, by
        have e : (J - 1) * 2 ^ m + (n - (J - 1) * 2 ^ m) = n := by omega
        rw [e]; exact reaches_refl 0 n⟩
    · have hS : ∀ z, z < (J - 1) * 2 ^ m → s2 z ≤ 2 ^ m :=
        fun z hz => hsmall z (by omega)
      obtain ⟨u, hu, hr⟩ := cross_gen (2 ^ m) ((J - 1) * 2 ^ m) hS _ n rfl hn (by omega)
      exact ⟨u, by omega, hr⟩
  obtain ⟨y, hy, hry⟩ := hreach
  -- leave the lap of J - 1 into the lap of J
  obtain ⟨u, hu, hru⟩ := lap_entry m (J - 1) _ y rfl hy (Or.inl (by omega))
  rw [hJP] at hru
  -- BoxMerge inside the lap of J
  obtain ⟨p, hp, hup, h0p⟩ := hbox u (by omega)
  have hup' : Reaches (0 + s2 J) u p := by rw [Nat.zero_add, hJs]; exact hup
  have h0p' : Reaches (0 + s2 J) 0 p := by rw [Nat.zero_add, hJs]; exact h0p
  have r1 := reaches_prefix hup' hp
  have r2 := reaches_prefix h0p' hp
  rw [Nat.add_zero] at r2
  exact ⟨J * 2 ^ m + p, reaches_trans hry (reaches_trans hru r1), r2⟩

theorem two_le_pow (m : Nat) (h : 1 ≤ m) : 2 ≤ 2 ^ m := by
  have := Nat.pow_le_pow_right (show 0 < 2 by decide) h; simpa using this

/-- **Theorem ST (F.40.1).** If certificates exist at unboundedly many scales m
    (with any drift K ≥ 2 satisfying K + m ≤ 2^m), every river meets river 1. -/
theorem conjecture_of_scales
    (h : ∀ m0, ∃ m K, m0 ≤ m ∧ 2 ≤ K ∧ K + m ≤ 2 ^ m ∧ BoxMerge K m) : ConjectureA := by
  intro n hn
  obtain ⟨m, K, hm, hK, hKm, hb⟩ := h n
  have hm2 : m < 2 ^ m := lt_two_pow' m
  have hpK : 4 ≤ 2 ^ K := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hK; simpa using this
  have hpKs : 2 ^ K = 2 * 2 ^ (K - 1) := by
    have e : K = (K - 1) + 1 := by omega
    conv => lhs; rw [e]
    rw [Nat.pow_succ]; omega
  have hJ1 : (2 ^ K - 1) % 2 = 1 := by omega
  have hJs : s2 (2 ^ K - 1) = K := by
    have := s2_compl K 0 (Nat.two_pow_pos K); simpa [s2_zero] using this
  have hpm := Nat.two_pow_pos m
  have hJm : 2 ^ m ≤ (2 ^ K - 1) * 2 ^ m := Nat.le_mul_of_pos_left _ (by omega)
  have hpow : 2 ^ (K + m) = 2 ^ K * 2 ^ m := Nat.pow_add 2 K m
  have hsmall : ∀ x, x < (2 ^ K - 1) * 2 ^ m → s2 x ≤ 2 ^ m := by
    intro x hx
    have hlt : x < 2 ^ (K + m) := by
      rw [hpow]
      have : (2 ^ K - 1) * 2 ^ m ≤ 2 ^ K * 2 ^ m := Nat.mul_le_mul_right _ (by omega)
      omega
    have := s2_le_of_lt_pow (K + m) x hlt; omega
  have h1 := lap_up K m (2 ^ K - 1) hK hb hJ1 hJs hsmall n hn (by omega)
  have h2 := lap_up K m (2 ^ K - 1) hK hb hJ1 hJs hsmall 1 (Nat.le_refl 1) (by
    have : 1 ≤ m := by omega
    have := two_le_pow m this; omega)
  exact (meet0_iff n 1).mp (meet_trans h1 (meet_symm h2))

theorem add_two_le_pow (m : Nat) (h : 2 ≤ m) : m + 2 ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : 2 ≤ k
    · have := ih hk; rw [Nat.pow_succ]; omega
    · have : k = 1 := by omega
      subst this; decide

/-- Fixed drift suffices: BoxMerge 2 m at unboundedly many scales implies the conjecture. -/
theorem conjecture_of_scales_two (h : ∀ m0, ∃ m, m0 ≤ m ∧ BoxMerge 2 m) : ConjectureA := by
  apply conjecture_of_scales
  intro m0
  obtain ⟨m, hm, hb⟩ := h (m0 + 2)
  exact ⟨m, 2, by omega, Nat.le_refl 2, by have := add_two_le_pow m (by omega); omega, hb⟩

/-- **Finite range from one certificate (F.40.1, corollary).**
    BoxMerge 2 m with t + m + 1 ≤ 2^m gives the conjecture for all n < 2^(t+m). -/
theorem below_of_boxMerge_two (m t : Nat) (ht : 1 ≤ t) (hb : BoxMerge 2 m)
    (hB : t + m + 1 ≤ 2 ^ m) : ∀ n, 1 ≤ n → n < 2 ^ (t + m) → Meet n 1 := by
  intro n hn hnt
  have hpt : 2 ≤ 2 ^ t := two_le_pow t ht
  have hpts : 2 ^ t = 2 * 2 ^ (t - 1) := by
    have e : t = (t - 1) + 1 := by omega
    conv => lhs; rw [e]
    rw [Nat.pow_succ]; omega
  have hJ1 : (2 ^ t + 1) % 2 = 1 := by omega
  have hJs : s2 (2 ^ t + 1) = 2 := by
    rw [s2_add_pow t 1 (by omega)]
    have : s2 1 = 1 := by have := s2_odd 0; simpa [s2_zero] using this
    omega
  have hpm := Nat.two_pow_pos m
  have hpow : 2 ^ (t + m) = 2 ^ t * 2 ^ m := Nat.pow_add 2 t m
  have hpow1 : 2 ^ (t + m + 1) = 2 * 2 ^ (t + m) := by rw [Nat.pow_succ]; omega
  have hJm : (2 ^ t + 1) * 2 ^ m = 2 ^ (t + m) + 2 ^ m := by rw [hpow, Nat.succ_mul]
  have hmt : 2 ^ m ≤ 2 ^ (t + m) := Nat.pow_le_pow_right (by omega) (by omega)
  have hsmall : ∀ x, x < (2 ^ t + 1) * 2 ^ m → s2 x ≤ 2 ^ m := by
    intro x hx
    have hlt : x < 2 ^ (t + m + 1) := by omega
    have := s2_le_of_lt_pow (t + m + 1) x hlt; omega
  have h1 := lap_up 2 m (2 ^ t + 1) (Nat.le_refl 2) hb hJ1 hJs hsmall n hn (by omega)
  have h2 := lap_up 2 m (2 ^ t + 1) (Nat.le_refl 2) hb hJ1 hJs hsmall 1 (Nat.le_refl 1)
    (by have := two_le_pow (t + m) (by omega); omega)
  exact (meet0_iff n 1).mp (meet_trans h1 (meet_symm h2))

/-- BoxMerge 2 4000: every T₂-start x ≤ 4000 reaches 4135 (< 2^13), as does 0. -/
theorem boxMerge_two_4000 : BoxMerge 2 4000 := by
  have hc := certB_sound 2 4000 4135 10000 (by native_decide)
  refine ⟨by decide, by decide, fun x hx => ⟨4135, ?_, hc x (by omega), hc 0 (by omega)⟩⟩
  have h13 : (2 : Nat) ^ 13 ≤ 2 ^ 4000 := pow2_mono (a := 13) (b := 4000) (by decide)
  have : (4135 : Nat) < 2 ^ 13 := by decide
  omega

/-- **Finite verification (F.40.2).** Every n with 1 ≤ n < 2^(2^4000 - 1) meets river 1. -/
theorem verified_below_tower : ∀ n, 1 ≤ n → n < 2 ^ (2 ^ 4000 - 1) → Meet n 1 := by
  have hP : (4002 : Nat) ≤ 2 ^ 4000 := by
    have h12 : (2 : Nat) ^ 12 ≤ 2 ^ 4000 := pow2_mono (a := 12) (b := 4000) (by decide)
    have : (4096 : Nat) = 2 ^ 12 := by decide
    omega
  have h := below_of_boxMerge_two 4000 (2 ^ 4000 - 4001) (by omega) boxMerge_two_4000
    (by omega)
  have e : 2 ^ 4000 - 4001 + 4000 = 2 ^ 4000 - 1 := by omega
  rw [e] at h
  exact h

end DR

/-
  Digest 1 — Core primitives for the A096303 candidate proof.
  Minimal self-contained replacement for DRCore (s₂, F, G, pivot, power helpers).
-/
namespace DR
namespace Cand

/-! ## Binary digit sum `s₂` and the map `F(x) = x + s₂(x)` -/

def s2 (n : Nat) : Nat :=
  if n = 0 then 0 else n % 2 + s2 (n / 2)
decreasing_by omega

def step (x : Nat) : Nat := x + s2 x

def iter : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => iter k (step x)

def OnRiver (a b : Nat) : Prop := ∃ k, iter k a = b

def ConjectureA : Prop := ∀ n, 1 ≤ n → ∃ p, OnRiver n p ∧ OnRiver 1 p

theorem iter_add (i j x : Nat) : iter (i + j) x = iter j (iter i x) := by
  induction i generalizing x with
  | zero => simp [iter]
  | succ i ih => rw [Nat.succ_add]; exact ih (step x)

theorem onRiver_trans {a b c : Nat} (h1 : OnRiver a b) (h2 : OnRiver b c) : OnRiver a c := by
  obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2
  exact ⟨i + j, by rw [iter_add, hi, hj]⟩

theorem s2_zero : s2 0 = 0 := by rw [s2]; simp

theorem s2_bit (y b : Nat) (hb : b < 2) : s2 (2 * y + b) = s2 y + b := by
  by_cases h : 2 * y + b = 0
  · obtain ⟨rfl, rfl⟩ : y = 0 ∧ b = 0 := by omega
    simp [s2_zero]
  · rw [s2]; simp only [h, ite_false]
    rw [show (2 * y + b) % 2 = b by omega, show (2 * y + b) / 2 = y by omega]; omega

theorem s2_even (y : Nat) : s2 (2 * y) = s2 y := by simpa using s2_bit y 0 (by omega)
theorem s2_odd (y : Nat) : s2 (2 * y + 1) = s2 y + 1 := s2_bit y 1 (by omega)
theorem s2_one : s2 1 = 1 := by simpa [s2_zero] using s2_odd 0
theorem s2_two : s2 2 = 1 := by simpa [s2_one] using s2_even 1
theorem s2_three : s2 3 = 2 := by simpa [s2_one] using s2_odd 1
theorem s2_four : s2 4 = 1 := by simpa [s2_two] using s2_even 2

theorem s2_eq (n : Nat) : s2 n = s2 (n / 2) + n % 2 := by
  simpa [Nat.div_add_mod] using s2_bit (n / 2) (n % 2) (Nat.mod_lt _ (by omega))

theorem s2_le_of_lt_pow : ∀ (m x : Nat), x < 2 ^ m → s2 x ≤ m
  | 0, x, hx => by simp at hx; subst hx; simp [s2_zero]
  | m + 1, x, hx => by
    have := Nat.pow_succ 2 m
    have := s2_le_of_lt_pow m (x / 2) (by omega)
    rw [s2_eq x]; omega

theorem s2_prefix (P : Nat) : ∀ (m x : Nat), x < 2 ^ m → s2 (P * 2 ^ m + x) = s2 P + s2 x
  | 0, x, hx => by simp at hx; subst hx; simp [s2_zero]
  | m + 1, x, hx => by
    have hp : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m
    have e : P * 2 ^ (m + 1) + x = 2 * (P * 2 ^ m + x / 2) + x % 2 := by
      have := Nat.div_add_mod x 2; rw [hp, ← Nat.mul_assoc]; generalize P * 2 ^ m = a; omega
    rw [e, s2_bit _ _ (Nat.mod_lt _ (by omega)), s2_prefix P m (x / 2) (by omega), s2_eq x]; omega

theorem s2_add_pow (m x : Nat) (hx : x < 2 ^ m) : s2 (2 ^ m + x) = 1 + s2 x := by
  simpa [s2_one] using s2_prefix 1 m x hx

theorem s2_pow (m : Nat) : s2 (2 ^ m) = 1 := by simpa [s2_zero] using s2_add_pow m 0 (Nat.two_pow_pos m)

theorem s2_compl : ∀ (m x : Nat), x < 2 ^ m → s2 (2 ^ m - 1 - x) + s2 x = m
  | 0, x, hx => by simp at hx; subst hx; simp [s2_zero]
  | m + 1, x, hx => by
    have hp : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m
    have e : 2 ^ (m + 1) - 1 - x = 2 * (2 ^ m - 1 - x / 2) + (1 - x % 2) := by
      have := Nat.div_add_mod x 2; omega
    rw [e, s2_bit _ _ (by omega), s2_eq x]
    have := s2_compl m (x / 2) (by omega); omega

/-! ## Shared power-of-two helpers -/

theorem lt_two_pow' : ∀ n, n < 2 ^ n
  | 0 => by decide
  | n + 1 => by have := lt_two_pow' n; rw [Nat.pow_succ]; omega

theorem pow2_mono {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by decide) h

theorem pow2_pred {n : Nat} (hn : 1 ≤ n) : 2 ^ n = 2 * 2 ^ (n - 1) := by
  have e : n = (n - 1) + 1 := by omega
  conv => lhs; rw [e]
  rw [Nat.pow_succ]; omega

/-- Single generic lemma replacing `twelve_le_pow`, `lin_le_pow`, `seven_le_pow`. -/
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

theorem pow2_above (X : Nat) (hX : 2 ≤ X) : ∃ a, 1 ≤ a ∧ X ≤ 2 ^ a ∧ 2 ^ (a - 1) ≤ X - 1 :=
  ⟨Nat.log2 (X - 1) + 1, by omega, by have := @Nat.lt_log2_self (X - 1); omega,
   by simpa using Nat.log2_self_le (show X - 1 ≠ 0 by omega)⟩

theorem log2_lt_of_lt (x w : Nat) (hw : 1 ≤ w) (h : x < 2 ^ w) : Nat.log2 x < w := by
  by_cases hx : x = 0
  · subst hx; simp [Nat.log2_zero]; omega
  · have h1 := Nat.log2_self_le hx
    rcases Nat.lt_or_ge (Nat.log2 x) w with h2 | h2
    · exact h2
    · have := pow2_mono h2; omega

/-! ## Cumulative maximum `G(x) = max_{u ≤ x} F(u)` and `pivot` -/

def G : Nat → Nat
  | 0 => step 0
  | n + 1 => max (G n) (step (n + 1))

theorem step_le_G {u x : Nat} (h : u ≤ x) : step u ≤ G x := by
  induction x with
  | zero => rw [show u = 0 by omega]; simp [G]
  | succ x ih =>
    simp only [G]
    by_cases hu : u = x + 1
    · subst hu; omega
    · have := ih (by omega); omega

theorem G_le {x M : Nat} (h : ∀ u, u ≤ x → step u ≤ M) : G x ≤ M := by
  induction x with
  | zero => simpa [G] using h 0 (Nat.le_refl 0)
  | succ x ih =>
    simp only [G]
    have := ih (fun u hu => h u (by omega)); have := h (x + 1) (Nat.le_refl _); omega

theorem G_attained (x : Nat) : ∃ u, u ≤ x ∧ G x = step u := by
  induction x with
  | zero => exact ⟨0, Nat.le_refl 0, rfl⟩
  | succ x ih =>
    obtain ⟨u, hu, he⟩ := ih; simp only [G]
    by_cases hc : step (x + 1) ≤ G x
    · exact ⟨u, by omega, by omega⟩
    · exact ⟨x + 1, Nat.le_refl _, by omega⟩

theorem G_mono {x y : Nat} (h : x ≤ y) : G x ≤ G y := G_le fun _ hu => step_le_G (by omega)

theorem G_le_add (x W : Nat) (hx : x < 2 ^ W) : G x ≤ x + W :=
  G_le fun u hu => by have := s2_le_of_lt_pow W u (by omega); unfold step; omega

theorem G_le_add' (x l : Nat) (hx : x ≤ 2 ^ l) (hl : 1 ≤ l) : G x ≤ x + l :=
  G_le fun u hu => by
    unfold step
    rcases Nat.lt_or_ge u (2 ^ l) with h | h
    · have := s2_le_of_lt_pow l u h; omega
    · rw [show u = 2 ^ l by omega, s2_pow]; omega

theorem G_pow_sub_one (a : Nat) : G (2 ^ a - 1) ≤ 2 ^ a - 1 + a :=
  G_le_add _ a (by have := Nat.two_pow_pos a; omega)

/-- **Pivot identity.** For `P = Q·2^a`, `Q ≥ 1`, `z < 2^a`:
    `G(P + z) = max(G(P − 1), P + s₂(P) + G(z))`. -/
theorem pivot (Q a z : Nat) (hQ : 1 ≤ Q) (hz : z < 2 ^ a) :
    G (Q * 2 ^ a + z) = max (G (Q * 2 ^ a - 1)) (Q * 2 ^ a + s2 (Q * 2 ^ a) + G z) := by
  have hpa := Nat.two_pow_pos a
  have hP : 1 ≤ Q * 2 ^ a := Nat.mul_le_mul hQ hpa
  have hsP : s2 (Q * 2 ^ a) = s2 Q := by simpa [s2_zero] using s2_prefix Q a 0 hpa
  have hstep : ∀ w, w < 2 ^ a → step (Q * 2 ^ a + w) = Q * 2 ^ a + s2 (Q * 2 ^ a) + step w := by
    intro w hw; unfold step; rw [s2_prefix Q a w hw, hsP]; omega
  apply Nat.le_antisymm
  · apply G_le; intro u hu
    by_cases hlow : u < Q * 2 ^ a
    · have := step_le_G (show u ≤ Q * 2 ^ a - 1 by omega); omega
    · have := step_le_G (show u - Q * 2 ^ a ≤ z by omega)
      rw [show u = Q * 2 ^ a + (u - Q * 2 ^ a) by omega, hstep _ (by omega)]; omega
  · have h1 := G_mono (show Q * 2 ^ a - 1 ≤ Q * 2 ^ a + z by omega)
    obtain ⟨w, hw, he⟩ := G_attained z
    have h2 := step_le_G (show Q * 2 ^ a + w ≤ Q * 2 ^ a + z by omega)
    rw [hstep w (by omega)] at h2; rw [he]; omega

/-! ## Windowed `G` for fast certified evaluation -/

def wmax (x : Nat) : Nat → Nat
  | 0 => step x
  | j + 1 => max (wmax x j) (step (x - (j + 1)))

theorem wmax_le_G (x : Nat) : ∀ j, wmax x j ≤ G x
  | 0 => step_le_G (Nat.le_refl x)
  | j + 1 => by simp only [wmax]; have := wmax_le_G x j; have := step_le_G (show x - (j + 1) ≤ x by omega); omega

theorem le_wmax (x : Nat) : ∀ j u, x - j ≤ u → u ≤ x → step u ≤ wmax x j
  | 0, u, h1, h2 => by rw [show u = x by omega]; exact Nat.le_refl _
  | j + 1, u, h1, h2 => by
    simp only [wmax]
    by_cases hu : x - j ≤ u
    · have := le_wmax x j u hu h2; omega
    · rw [show u = x - (j + 1) by omega]; omega

theorem G_eq_wmax (W x : Nat) (hx : x < 2 ^ W) : G x = wmax x W := by
  apply Nat.le_antisymm _ (wmax_le_G x W)
  apply G_le; intro u hu
  by_cases h : x - W ≤ u
  · exact le_wmax x W u h hu
  · have := s2_le_of_lt_pow W u (by omega)
    have := le_wmax x W x (by omega) (Nat.le_refl x); unfold step at *; omega

@[irreducible] def w17 (x : Nat) : Nat := wmax x 17

theorem G_eq_w17 {x : Nat} (hx : x < 2 ^ 17) : G x = w17 x := by unfold w17; exact G_eq_wmax 17 x hx

end Cand
end DR

/-
  A096303 (binary digital river): core library.

  Lean 4.19.0, core only (no Mathlib). This module holds:
  * s₂ lemmas (bits, prefix decomposition, complement identity, max-ones bound)
  * handoff v1 Lemma 2.1 (`downward`) and Corollary 2.2 (`family`)
  * handoff v1 Lemma 1.1 (`no_two_self`), Lemma 1.2 (`pow2_descent`)
  * handoff v1 Theorem 3.1 (`bitbudget`)
  * the reduction `conjecture_of_certificates`, plus `cert_mono`
  * a verified Boolean certificate checker (`certB_sound`)

  The module is precompiled (precompileModules := true), so `native_decide`
  in downstream modules runs native code.
-/

namespace DR

def s2 (n : Nat) : Nat :=
  if h : n = 0 then 0 else n % 2 + s2 (n / 2)
decreasing_by omega

theorem s2_zero : s2 0 = 0 := by rw [s2]; simp

theorem s2_bit (y b : Nat) (hb : b < 2) : s2 (2 * y + b) = s2 y + b := by
  by_cases h : 2 * y + b = 0
  · have hy : y = 0 := by omega
    have hb0 : b = 0 := by omega
    subst hy; subst hb0; simp [s2_zero]
  · rw [s2]; simp only [h, dite_false]
    have h1 : (2 * y + b) % 2 = b := by omega
    have h2 : (2 * y + b) / 2 = y := by omega
    rw [h1, h2]; omega

theorem s2_even (y : Nat) : s2 (2 * y) = s2 y := by
  have := s2_bit y 0 (by omega); simpa using this

theorem s2_odd (y : Nat) : s2 (2 * y + 1) = s2 y + 1 := s2_bit y 1 (by omega)

/-- decomposition of any n -/
theorem s2_eq (n : Nat) : s2 n = s2 (n / 2) + n % 2 := by
  have h := s2_bit (n / 2) (n % 2) (Nat.mod_lt _ (by omega))
  have e : 2 * (n / 2) + n % 2 = n := Nat.div_add_mod n 2
  rw [e] at h; exact h

theorem s2_pos (n : Nat) (h : 1 ≤ n) : 1 ≤ s2 n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [s2_eq n]
    by_cases h2 : n % 2 = 1
    · omega
    · have : 1 ≤ n / 2 := by omega
      have := ih (n / 2) (by omega) this
      omega

theorem s2_le_of_lt_pow (m x : Nat) (hx : x < 2 ^ m) : s2 x ≤ m := by
  induction m generalizing x with
  | zero => have : x = 0 := by simp at hx; omega
            subst this; simp [s2_zero]
  | succ m ih =>
    rw [s2_eq x]
    have hp : 2 ^ (m+1) = 2 ^ m * 2 := by rw [Nat.pow_succ]
    have : x / 2 < 2 ^ m := by omega
    have := ih (x / 2) this
    omega

theorem s2_le_self (x : Nat) : s2 x ≤ x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rw [s2_eq x]
    by_cases h : x = 0
    · subst h; simp [s2_zero]
    · have := ih (x / 2) (by omega); omega

/-- prefix decomposition -/
theorem s2_prefix (P m x : Nat) (hx : x < 2 ^ m) : s2 (P * 2 ^ m + x) = s2 P + s2 x := by
  induction m generalizing x with
  | zero => have : x = 0 := by simp at hx; omega
            subst this; simp [s2_zero]
  | succ m ih =>
    have hp : 2 ^ (m+1) = 2 ^ m * 2 := by rw [Nat.pow_succ]
    have e : P * 2 ^ (m+1) + x = 2 * (P * 2 ^ m + x / 2) + x % 2 := by
      rw [hp, ← Nat.mul_assoc]
      have := Nat.div_add_mod x 2
      generalize P * 2 ^ m = a
      omega
    rw [e, s2_bit _ _ (Nat.mod_lt _ (by omega)), ih (x / 2) (by omega), s2_eq x]
    omega

theorem s2_add_pow (m x : Nat) (hx : x < 2 ^ m) : s2 (2 ^ m + x) = 1 + s2 x := by
  have := s2_prefix 1 m x hx
  rw [Nat.one_mul] at this
  have h1 : s2 1 = 1 := by
    have := s2_odd 0; simpa [s2_zero] using this
  rw [this, h1]

theorem s2_pow (m : Nat) : s2 (2 ^ m) = 1 := by
  have := s2_add_pow m 0 (Nat.two_pow_pos m)
  simpa [s2_zero] using this

theorem s2_succ_le (x : Nat) : s2 (x + 1) ≤ s2 x + 1 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    have hd := Nat.div_add_mod x 2
    generalize hy : x / 2 = y at hd
    by_cases h : x % 2 = 0
    · have e : x + 1 = 2 * y + 1 := by omega
      have e2 : x = 2 * y := by omega
      rw [e, s2_odd, e2, s2_even]; omega
    · have e : x + 1 = 2 * (y + 1) := by omega
      have e2 : x = 2 * y + 1 := by omega
      have hlt : y < x := by omega
      have := ih y hlt
      rw [e, s2_even, e2, s2_odd]; omega

/-- complement identity -/
theorem s2_compl (t v : Nat) (hv : v < 2 ^ t) : s2 (2 ^ t - 1 - v) + s2 v = t := by
  induction t generalizing v with
  | zero => have : v = 0 := by simp at hv; omega
            subst this; simp [s2_zero]
  | succ t ih =>
    have hp : 2 ^ (t+1) = 2 ^ t * 2 := by rw [Nat.pow_succ]
    have hpos := Nat.two_pow_pos t
    have hy : v / 2 < 2 ^ t := by omega
    have e : 2 ^ (t+1) - 1 - v = 2 * (2 ^ t - 1 - v / 2) + (1 - v % 2) := by omega
    rw [e, s2_bit _ _ (by omega), s2_eq v]
    have := ih (v / 2) hy
    omega

/-- max value with few ones: x < 2^D, s2 x ≤ k ≤ D → x + 2^(D-k) ≤ 2^D -/
theorem maxones (D x k : Nat) (hx : x < 2 ^ D) (hk : k ≤ D) (hs : s2 x ≤ k) :
    x + 2 ^ (D - k) ≤ 2 ^ D := by
  induction D generalizing x k with
  | zero => have : x = 0 := by simp at hx; omega
            subst this; have : k = 0 := by omega
            subst this; simp
  | succ D ih =>
    have hp : 2 ^ (D+1) = 2 ^ D * 2 := by rw [Nat.pow_succ]
    have hy : x / 2 < 2 ^ D := by omega
    rw [s2_eq x] at hs
    by_cases hb : x % 2 = 1
    · -- low bit 1
      have hk1 : 1 ≤ k := by omega
      have := ih (x / 2) (k - 1) hy (by omega) (by omega)
      have e : D - (k - 1) = D + 1 - k := by omega
      rw [e] at this
      -- 2^(D+1-k) = 2 * 2^(D-k) when k ≤ D ... handle k = D+1 separately
      by_cases hkD : k = D + 1
      · subst hkD; simp at this ⊢; omega
      · have e2 : D + 1 - k = (D - k) + 1 := by omega
        rw [e2, Nat.pow_succ] at this
        have e3 : D + 1 - k = (D - k) + 1 := by omega
        rw [e3, Nat.pow_succ]
        have hq := Nat.two_pow_pos (D - k)
        omega
    · by_cases hkD : k = D + 1
      · subst hkD; simp; omega
      · have := ih (x / 2) k hy (by omega) (by omega)
        have e3 : D + 1 - k = (D - k) + 1 := by omega
        rw [e3, Nat.pow_succ]
        omega


/-! ## Rivers with drift -/

def T (c n : Nat) : Nat := n + s2 n + c

def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0,     x => x
  | k + 1, x => iter f k (f x)

theorem iter_add (f : Nat → Nat) (m n x : Nat) :
    iter f (m + n) x = iter f n (iter f m x) := by
  induction m generalizing x with
  | zero => simp [iter]
  | succ m ih =>
    rw [Nat.add_right_comm m 1 n]
    simp only [iter]
    exact ih (f x)

theorem iter_succ' (f : Nat → Nat) (k x : Nat) : iter f (k + 1) x = f (iter f k x) := by
  have := iter_add f k 1 x; simpa [iter] using this

theorem iter_mono (c k x : Nat) : x ≤ iter (T c) k x := by
  induction k generalizing x with
  | zero => simp [iter]
  | succ k ih => simp only [iter]; have := ih (T c x); unfold T at *; omega

/-- x reaches v under T c -/
def Reaches (c x v : Nat) : Prop := ∃ k, iter (T c) k x = v

theorem reaches_refl (c x : Nat) : Reaches c x x := ⟨0, rfl⟩

theorem reaches_trans {c x y z : Nat} (h1 : Reaches c x y) (h2 : Reaches c y z) :
    Reaches c x z := by
  obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2
  exact ⟨i + j, by rw [iter_add, hi, hj]⟩

theorem reaches_le {c x v : Nat} (h : Reaches c x v) : x ≤ v := by
  obtain ⟨k, hk⟩ := h; rw [← hk]; exact iter_mono c k x

/-- translation: inside the block [2^m, 2^(m+1)), T c acts as 2^m + T (c+1) -/
theorem T_shift (c m u : Nat) (hu : u < 2 ^ m) :
    T c (2 ^ m + u) = 2 ^ m + T (c + 1) u := by
  unfold T; rw [s2_add_pow m u hu]; omega

theorem iter_shift (c m : Nat) : ∀ k u, iter (T (c+1)) k u < 2 ^ m →
    iter (T c) k (2 ^ m + u) = 2 ^ m + iter (T (c+1)) k u := by
  intro k
  induction k with
  | zero => intro u _; simp [iter]
  | succ k ih =>
    intro u h
    simp only [iter] at h ⊢
    have hu : u < 2 ^ m := by
      have h1 := iter_mono (c+1) k (T (c+1) u)
      have h2 : u ≤ T (c+1) u := by unfold T; omega
      omega
    rw [T_shift c m u hu]
    exact ih _ h

theorem reaches_shift {c m u J : Nat} (h : Reaches (c+1) u J) (hJ : J < 2 ^ m) :
    Reaches c (2 ^ m + u) (2 ^ m + J) := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, by rw [iter_shift c m k u (by rw [hk]; exact hJ), hk]⟩

/-- entering the block: from x < 2^m the T c orbit hits [2^m, 2^m + m + c - 1] -/
theorem entry (c m : Nat) : ∀ d x, 2 ^ m - x = d → x < 2 ^ m → (1 ≤ c ∨ 1 ≤ x) →
    ∃ u, u + 1 ≤ m + c ∧ Reaches c x (2 ^ m + u) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
  intro x hd hx hpos
  have hs := s2_le_of_lt_pow m x hx
  have hs1 : 1 ≤ s2 x + c := by
    rcases hpos with h | h
    · omega
    · have := s2_pos x h; omega
  by_cases hy : 2 ^ m ≤ T c x
  · refine ⟨T c x - 2 ^ m, ?_, ⟨1, ?_⟩⟩
    · unfold T at *; omega
    · simp only [iter]; unfold T at *; omega
  · have hy' : T c x < 2 ^ m := by omega
    have hgt : x < T c x := by unfold T; omega
    obtain ⟨u, hu, hr⟩ := ih (2 ^ m - T c x) (by omega) (T c x) rfl hy' (Or.inr (by omega))
    exact ⟨u, hu, reaches_trans ⟨1, rfl⟩ hr⟩

/-- **v1 Lemma 2.1 (downward transfer).**
    If T (c+1) sends all starts 0..N to J with m + c ≤ N + 1 and J < 2^m,
    then T c sends all starts in [0, 2^m + N] (excluding 0 when c = 0) to 2^m + J. -/
theorem downward (c m N J : Nat) (hN : m + c ≤ N + 1) (hJ : J < 2 ^ m)
    (hcert : ∀ x, x ≤ N → Reaches (c+1) x J) :
    ∀ x, x ≤ 2 ^ m + N → (1 ≤ c ∨ 1 ≤ x) → Reaches c x (2 ^ m + J) := by
  intro x hx hpos
  by_cases hlow : x < 2 ^ m
  · obtain ⟨u, hu, hr⟩ := entry c m _ x rfl hlow hpos
    exact reaches_trans hr (reaches_shift (hcert u (by omega)) hJ)
  · have e : x = 2 ^ m + (x - 2 ^ m) := by omega
    rw [e]
    exact reaches_shift (hcert _ (by omega)) hJ


/-- **v1 Corollary 2.2 (certificate family).** -/
theorem family (K m0 N J : Nat) (hN : m0 + K ≤ N + 2) (hJ : J < 2 ^ m0)
    (hcert : ∀ x, x ≤ N → Reaches K x J) :
    ∀ j, j ≤ K → ∃ N' J', N' + 2 ^ m0 = 2 ^ (m0 + j) + N ∧ J' + 2 ^ m0 = 2 ^ (m0 + j) + J ∧
      ∀ x, x ≤ N' → (1 ≤ K - j ∨ 1 ≤ x) → Reaches (K - j) x J' := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨N, J, by simp; omega, by simp; omega, fun x hx _ => by simpa using hcert x hx⟩
  | succ j ih =>
    intro hj
    obtain ⟨N', J', hN', hJ', hc'⟩ := ih (by omega)
    have hmono : 2 ^ m0 ≤ 2 ^ (m0 + j) := Nat.pow_le_pow_right (by omega) (by omega)
    have hp : 2 ^ (m0 + (j + 1)) = 2 ^ (m0 + j) * 2 := by
      rw [← Nat.add_assoc, Nat.pow_succ]
    have hcK : K - (j + 1) + 1 = K - j := by omega
    have hcert' : ∀ x, x ≤ N' → Reaches (K - (j + 1) + 1) x J' := by
      intro x hx; rw [hcK]; exact hc' x hx (Or.inl (by omega))
    have hd := downward (K - (j + 1)) (m0 + j) N' J' (by omega) (by omega) hcert'
    refine ⟨2 ^ (m0 + j) + N', 2 ^ (m0 + j) + J', by omega, by omega, ?_⟩
    intro x hx hpos
    exact hd x hx hpos


/-! ## Merging for the original map F = T 0 -/

def Meet0 (a b : Nat) : Prop := ∃ v, Reaches 0 a v ∧ Reaches 0 b v

theorem reaches_total {c x v w : Nat} (hv : Reaches c x v) (hw : Reaches c x w) :
    Reaches c v w ∨ Reaches c w v := by
  obtain ⟨i, hi⟩ := hv; obtain ⟨j, hj⟩ := hw
  by_cases h : i ≤ j
  · left; refine ⟨j - i, ?_⟩
    rw [← hi, ← iter_add, Nat.add_sub_cancel' h, hj]
  · right; refine ⟨i - j, ?_⟩
    rw [← hj, ← iter_add, Nat.add_sub_cancel' (by omega), hi]

theorem meet_symm {a b : Nat} (h : Meet0 a b) : Meet0 b a := by
  obtain ⟨v, h1, h2⟩ := h; exact ⟨v, h2, h1⟩

theorem meet_trans {a b c : Nat} (h1 : Meet0 a b) (h2 : Meet0 b c) : Meet0 a c := by
  obtain ⟨v, hav, hbv⟩ := h1; obtain ⟨w, hbw, hcw⟩ := h2
  rcases reaches_total hbv hbw with h | h
  · exact ⟨w, reaches_trans hav h, hcw⟩
  · exact ⟨v, hav, reaches_trans hcw h⟩

theorem T0_gt (n : Nat) (h : 1 ≤ n) : n < T 0 n := by
  have := s2_pos n h; unfold T; omega

/-- a generated number merges with its (smaller) generator -/
theorem gen_descent {n v : Nat} (hn : 1 ≤ n) (hv : T 0 v = n) :
    1 ≤ v ∧ v < n ∧ Meet0 n v := by
  have hv0 : v ≠ 0 := by
    intro h; subst h; rw [T, s2_zero] at hv; omega
  have hlt : v < n := by have := T0_gt v (by omega); omega
  exact ⟨by omega, hlt, ⟨n, reaches_refl 0 n, ⟨1, by simp [iter, hv]⟩⟩⟩

/-- first index satisfying a decidable predicate -/
theorem first_index (p : Nat → Prop) [DecidablePred p] :
    ∀ L, p L → ∃ i, i ≤ L ∧ p i ∧ ∀ j, j < i → ¬ p j := by
  intro L
  induction L with
  | zero => intro h; exact ⟨0, by omega, h, fun j hj => absurd hj (by omega)⟩
  | succ L ih =>
    intro h
    by_cases hex : ∃ j, j ≤ L ∧ p j
    · obtain ⟨j, hjL, hj⟩ := hex
      obtain ⟨i, hiL, hi, hmin⟩ := ih_aux p L j hjL hj
      exact ⟨i, by omega, hi, hmin⟩
    · refine ⟨L + 1, by omega, h, fun j hj hpj => hex ⟨j, by omega, hpj⟩⟩
where
  ih_aux (p : Nat → Prop) [DecidablePred p] (L j : Nat) (hjL : j ≤ L) (hj : p j) :
      ∃ i, i ≤ L ∧ p i ∧ ∀ k, k < i → ¬ p k := by
    induction j using Nat.strongRecOn with
    | ind j ihj =>
      by_cases hex : ∃ k, k < j ∧ p k
      · obtain ⟨k, hkj, hk⟩ := hex
        exact ihj k hkj (by omega) hk
      · exact ⟨j, hjL, hj, fun k hk hpk => hex ⟨k, hk, hpk⟩⟩

/-- **v1 Lemma 1.1**: two consecutive integers are never both self numbers. -/
theorem no_two_self (a : Nat) : (∃ v, T 0 v = a) ∨ (∃ v, T 0 v = a + 1) := by
  have hL : a < T 0 (a + 1) := by unfold T; omega
  obtain ⟨i, _, hi, hmin⟩ := first_index (fun i => a < T 0 i) (a + 1) hL
  have hi0 : i ≠ 0 := by
    intro h; subst h; rw [T, s2_zero] at hi; omega
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  have hprev : T 0 i' ≤ a := by have := hmin i' (by omega); omega
  have hstep : T 0 (i' + 1) ≤ T 0 i' + 2 := by
    have := s2_succ_le i'; unfold T; omega
  by_cases h : T 0 (i' + 1) = a + 1
  · exact Or.inr ⟨i' + 1, h⟩
  · left; refine ⟨i', ?_⟩
    have : T 0 (i' + 1) = a + 2 := by omega
    omega

theorem s2_eq_one (x : Nat) (h : s2 x = 1) : ∃ t, x = 2 ^ t := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    have hd := Nat.div_add_mod x 2
    rw [s2_eq x] at h
    by_cases hb : x % 2 = 1
    · have hy : s2 (x / 2) = 0 := by omega
      have : x / 2 = 0 := by
        by_cases h0 : x / 2 = 0
        · exact h0
        · have := s2_pos (x / 2) (by omega); omega
      exact ⟨0, by simp; omega⟩
    · have hy : s2 (x / 2) = 1 := by omega
      have hx0 : x ≠ 0 := by intro h0; subst h0; simp [s2_zero] at hy
      obtain ⟨t, ht⟩ := ih (x / 2) (by omega) hy
      exact ⟨t + 1, by rw [Nat.pow_succ]; omega⟩

/-- Monotonicity of `2^·`, stated so that elaboration never evaluates a large power. -/
theorem pow2_mono {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by decide) h

theorem lt_two_pow' (t : Nat) : t < 2 ^ t := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.pow_succ]; omega

/-- complement form of F on the last 2^t block below 2^t -/
theorem T0_compl (t v : Nat) (hv : v < 2 ^ t) :
    T 0 (2 ^ t - 1 - v) + T 0 v = 2 ^ t + t - 1 := by
  have := s2_compl t v hv
  unfold T; omega

/-- **v1 Lemma 1.2**: every power of two greater than 1 merges with a smaller start. -/
theorem pow2_descent (t : Nat) (ht : 1 ≤ t) :
    ∃ a, 1 ≤ a ∧ a < 2 ^ t ∧ Meet0 (2 ^ t) a := by
  have hn : 1 ≤ 2 ^ t := Nat.two_pow_pos t
  by_cases hg : ∃ v, T 0 v = 2 ^ t
  · obtain ⟨v, hv⟩ := hg
    obtain ⟨h1, h2, h3⟩ := gen_descent hn hv
    exact ⟨v, h1, h2, h3⟩
  · -- t = 1 is generated by 1
    have ht2 : 2 ≤ t := by
      by_cases h : t = 1
      · subst h; exfalso; apply hg
        have h1 : s2 1 = 1 := by have := s2_odd 0; simpa [s2_zero] using this
        exact ⟨1, by unfold T; rw [h1]⟩
      · omega
    have htt := lt_two_pow' t
    -- t - 1 is self
    have hself : ¬ ∃ v, T 0 v = t - 1 := by
      rintro ⟨v, hv⟩
      have hvle : v ≤ t - 1 := by unfold T at hv; omega
      have hvlt : v < 2 ^ t := by omega
      have := T0_compl t v hvlt
      apply hg; exact ⟨2 ^ t - 1 - v, by omega⟩
    rcases no_two_self (t - 2) with ⟨v, hv⟩ | ⟨v, hv⟩
    · have hvle : v ≤ t - 2 := by unfold T at hv; omega
      have hvlt : v < 2 ^ t := by omega
      have hc := T0_compl t v hvlt
      have hT : T 0 (2 ^ t) = 2 ^ t + 1 := by unfold T; rw [s2_pow]
      refine ⟨2 ^ t - 1 - v, by omega, by omega, ⟨2 ^ t + 1, ⟨1, ?_⟩, ⟨1, ?_⟩⟩⟩
      · simp [iter, hT]
      · simp only [iter] <;> omega
    · exfalso; apply hself; exact ⟨v, by omega⟩


/-! ## Bit-budget descent (v1 Theorem 3.1) -/

theorem T_prefix (c P m x : Nat) (hx : x < 2 ^ m) :
    T c (P * 2 ^ m + x) = P * 2 ^ m + T (c + s2 P) x := by
  unfold T; rw [s2_prefix P m x hx]
  generalize P * 2 ^ m = A
  omega

theorem iter_prefix (c P m : Nat) : ∀ k u, iter (T (c + s2 P)) k u < 2 ^ m →
    iter (T c) k (P * 2 ^ m + u) = P * 2 ^ m + iter (T (c + s2 P)) k u := by
  intro k
  induction k with
  | zero => intro u _; simp [iter]
  | succ k ih =>
    intro u h
    simp only [iter] at h ⊢
    have hu : u < 2 ^ m := by
      have h1 := iter_mono (c + s2 P) k (T (c + s2 P) u)
      have h2 : u ≤ T (c + s2 P) u := by unfold T; omega
      omega
    rw [T_prefix c P m u hu]
    exact ih _ h

theorem reaches_prefix {c P m u J : Nat} (h : Reaches (c + s2 P) u J) (hJ : J < 2 ^ m) :
    Reaches c (P * 2 ^ m + u) (P * 2 ^ m + J) := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, by rw [iter_prefix c P m k u (by rw [hk]; exact hJ), hk]⟩

/-- discrete intermediate value theorem for functions that grow by at most 1 -/
theorem ivt (g : Nat → Nat) (hg : ∀ j, g (j + 1) ≤ g j + 1) (V : Nat) :
    ∀ L, g 0 ≤ V → V ≤ g L → ∃ j, j ≤ L ∧ g j = V := by
  intro L
  induction L with
  | zero => intro h0 h1; exact ⟨0, Nat.le_refl 0, by omega⟩
  | succ L ih =>
    intro h0 h1
    by_cases h : V ≤ g L
    · obtain ⟨j, hj, hgj⟩ := ih h0 h; exact ⟨j, by omega, hgj⟩
    · have := hg L; exact ⟨L + 1, Nat.le_refl _, by omega⟩

theorem div_pow_succ (n j : Nat) : n / 2 ^ (j + 1) = n / 2 ^ j / 2 := by
  rw [Nat.div_div_eq_div_mul, Nat.pow_succ]

/-- the adaptive cut: some m ≤ D has m + s2 (n / 2^m) = D -/
theorem cut (n D : Nat) (h0 : s2 n ≤ D) :
    ∃ m, m ≤ D ∧ m + s2 (n / 2 ^ m) = D := by
  have hg : ∀ j, (j + 1) + s2 (n / 2 ^ (j + 1)) ≤ (j + s2 (n / 2 ^ j)) + 1 := by
    intro j
    rw [div_pow_succ, s2_eq (n / 2 ^ j)]
    omega
  have hD : D ≤ D + s2 (n / 2 ^ D) := by omega
  have h00 : 0 + s2 (n / 2 ^ 0) ≤ D := by simpa using h0
  exact ivt (fun j => j + s2 (n / 2 ^ j)) hg D D h00 hD

/-- **v1 Theorem 3.1 (bit-budget descent).** One T_K certificate makes every n > 1 with
    s₂(n) ≤ K merge with a strictly smaller positive start. -/
theorem bitbudget (K m0 N J : Nat) (hm0 : 1 ≤ m0) (hN1 : 1 ≤ N)
    (hN : m0 + K ≤ N + 2) (hJ : J < 2 ^ m0)
    (hcert : ∀ x, x ≤ N → Reaches K x J) :
    ∀ n, 1 < n → s2 n ≤ K → ∃ a, 1 ≤ a ∧ a < n ∧ Meet0 n a := by
  intro n hn hs
  have hfam := family K m0 N J hN hJ hcert
  have hmono : 2 ^ m0 ≤ 2 ^ (m0 + K) := Nat.pow_le_pow_right (by omega) (by omega)
  by_cases hsmall : n < 2 ^ (m0 + K)
  · -- small case: the drift-0 member of the family covers n directly
    obtain ⟨N0, J0, hN0, _, hc0⟩ := hfam K (Nat.le_refl K)
    rw [Nat.sub_self] at hc0
    have hmx := maxones (m0 + K) n K hsmall (by omega) hs
    have e : m0 + K - K = m0 := by omega
    rw [e] at hmx
    refine ⟨1, Nat.le_refl 1, hn, ⟨J0, hc0 n (by omega) (Or.inr (by omega)),
      hc0 1 (by omega) (Or.inr (Nat.le_refl 1))⟩⟩
  · -- large case: adaptive binary cut
    have hbig : 2 ^ (m0 + K) ≤ n := by omega
    obtain ⟨m, hmD, hm⟩ := cut n (m0 + K) (by omega)
    obtain ⟨P, hP⟩ : ∃ P, P = n / 2 ^ m := ⟨_, rfl⟩
    obtain ⟨u, hu⟩ : ∃ u, u = n % 2 ^ m := ⟨_, rfl⟩
    rw [← hP] at hm
    have hnPu : n = P * 2 ^ m + u := by
      have := Nat.div_add_mod n (2 ^ m); rw [← hP, ← hu, Nat.mul_comm] at this; omega
    have hult : u < 2 ^ m := by rw [hu]; exact Nat.mod_lt _ (Nat.two_pow_pos m)
    have hmle : 2 ^ m ≤ 2 ^ (m0 + K) := Nat.pow_le_pow_right (by omega) hmD
    have hP1 : 1 ≤ P := by
      rw [hP]; exact Nat.div_pos (by omega) (Nat.two_pow_pos m)
    have hsP := s2_pos P hP1
    have hsn : s2 n = s2 P + s2 u := by rw [hnPu]; exact s2_prefix P m u hult
    -- the drift of the low block
    have hcK : s2 P ≤ K := by omega
    obtain ⟨N', J', hN', hJ', hc'⟩ := hfam (K - s2 P) (by omega)
    have e1 : m0 + (K - s2 P) = m := by omega
    have e2 : K - (K - s2 P) = s2 P := by omega
    rw [e1] at hN' hJ'; rw [e2] at hc'
    have hmm0 : m0 ≤ m := by omega
    have hmono2 : 2 ^ m0 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hmm0
    have hJ'm : J' < 2 ^ m := by omega
    have hcert' : ∀ x, x ≤ N' → Reaches (0 + s2 P) x J' := by
      intro x hx; rw [Nat.zero_add]; exact hc' x hx (Or.inl (by omega))
    have hsu : s2 u ≤ m - m0 := by omega
    have hmx := maxones m u (m - m0) hult (by omega) hsu
    have e3 : m - (m - m0) = m0 := by omega
    rw [e3] at hmx
    have huN : u ≤ N' := by omega
    have hA1 : 1 ≤ P * 2 ^ m := Nat.mul_le_mul hP1 (Nat.two_pow_pos m)
    by_cases hu0 : u = 0
    · -- n = P * 2^m exactly
      subst hu0
      by_cases hg : ∃ v, T 0 v = n
      · obtain ⟨v, hv⟩ := hg
        obtain ⟨h1, h2, h3⟩ := gen_descent (by omega) hv
        exact ⟨v, h1, h2, h3⟩
      · by_cases hw : s2 n = 1
        · obtain ⟨t, ht⟩ := s2_eq_one n hw
          have ht1 : 1 ≤ t := by
            by_cases h : t = 0
            · subst h; simp at ht; omega
            · omega
          rw [ht]; exact pow2_descent t ht1
        · rcases no_two_self n with hgen | ⟨v, hv⟩
          · exact absurd hgen hg
          · have hTn : n + 2 ≤ T 0 n := by
              have : 2 ≤ s2 n := by have := s2_pos n (by omega); omega
              unfold T; omega
            have hv0 : v ≠ 0 := by intro h; subst h; rw [T, s2_zero] at hv; omega
            have hvle : v ≤ n + 1 := by unfold T at hv; omega
            have hvne1 : v ≠ n + 1 := by
              intro h; subst h; have := T0_gt (n + 1) (by omega); omega
            have hvne : v ≠ n := by intro h; subst h; omega
            have r0 := reaches_prefix (hcert' 0 (by omega)) hJ'm
            have r1 := reaches_prefix (hcert' 1 (by omega)) hJ'm
            rw [Nat.add_zero] at r0
            have hn1 : n + 1 = P * 2 ^ m + 1 := by omega
            have m1 : Meet0 n (n + 1) := by
              refine ⟨P * 2 ^ m + J', ?_, ?_⟩
              · rw [hnPu]; exact r0
              · rw [hn1]; exact r1
            have m2 : Meet0 (n + 1) v := ⟨n + 1, reaches_refl 0 _, ⟨1, by simp [iter, hv]⟩⟩
            exact ⟨v, by omega, by omega, meet_trans m1 m2⟩
    · -- u > 0: merge with the prefix P * 2^m
      have r0 := reaches_prefix (hcert' 0 (by omega)) hJ'm
      have ru := reaches_prefix (hcert' u huN) hJ'm
      rw [Nat.add_zero] at r0
      refine ⟨P * 2 ^ m, hA1, by omega, ⟨P * 2 ^ m + J', ?_, r0⟩⟩
      rw [hnPu]; exact ru


/-! ## The reduction theorem -/

/-- A T_K prefix certificate: starts 0..N of T_K all reach J, with
    max(1, m0+K-2) ≤ N ≤ J < 2^m0. -/
def CertK (K : Nat) : Prop :=
  ∃ m0 N J, 1 ≤ m0 ∧ 1 ≤ N ∧ m0 + K ≤ N + 2 ∧ N ≤ J ∧ J < 2 ^ m0 ∧
    ∀ x, x ≤ N → Reaches K x J

/-- Certificates propagate downward (so "infinitely many K" ⟺ "all K ≥ 1"). -/
theorem cert_mono (K K' : Nat) (h : CertK K) (h1 : 1 ≤ K') (h2 : K' ≤ K) : CertK K' := by
  obtain ⟨m0, N, J, hm0, hN1, hN, hNJ, hJ, hc⟩ := h
  obtain ⟨N', J', hN', hJ', hc'⟩ := family K m0 N J hN hJ hc (K - K') (by omega)
  have e : K - (K - K') = K' := by omega
  rw [e] at hc'
  have hmono : 2 ^ m0 ≤ 2 ^ (m0 + (K - K')) := Nat.pow_le_pow_right (by omega) (by omega)
  exact ⟨m0 + (K - K'), N', J', by omega, by omega, by omega, by omega, by omega,
    fun x hx => hc' x hx (Or.inl h1)⟩

/-- **Reduction theorem.** If T_K certificates exist for arbitrarily large K,
    every positive F-orbit merges with the orbit of 1. -/
theorem reduction (hCC : ∀ K0, ∃ K, K0 ≤ K ∧ CertK K) : ∀ n, 1 ≤ n → Meet0 n 1 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h1 : n = 1
    · subst h1; exact ⟨1, reaches_refl 0 1, reaches_refl 0 1⟩
    · obtain ⟨K, hK, m0, N, J, hm0, hN1, hN, -, hJ, hc⟩ := hCC (s2 n + 1)
      obtain ⟨a, ha1, han, hma⟩ :=
        bitbudget K m0 N J hm0 hN1 hN hJ hc n (by omega) (by omega)
      exact meet_trans hma (ih a han ha1)

/-! ## Connecting to the plain statement -/

/-- One step of the binary digital river: n ↦ n + s₂(n). -/
def step (n : Nat) : Nat := n + s2 n

theorem T0_eq_step : T 0 = step := by funext n; simp [T, step]

/-- x lies on river a. -/
def OnRiver (a x : Nat) : Prop := ∃ k, iter step k a = x

/-- Rivers a and b meet. -/
def Meet (a b : Nat) : Prop := ∃ x, OnRiver a x ∧ OnRiver b x

/-- **The binary digital river conjecture**: every positive river meets river 1. -/
def ConjectureA : Prop := ∀ n, 1 ≤ n → Meet n 1

theorem meet0_iff (a b : Nat) : Meet0 a b ↔ Meet a b := by
  unfold Meet0 Meet Reaches OnRiver; rw [T0_eq_step]

/-- **Main theorem**: certificates for unboundedly many drifts imply the conjecture. -/
theorem conjecture_of_certificates (hCC : ∀ K0, ∃ K, K0 ≤ K ∧ CertK K) : ConjectureA :=
  fun n hn => (meet0_iff n 1).mp (reduction hCC n hn)


/-! ## Checking a concrete certificate -/

/-- Boolean check: does the T_K orbit of x hit J within `fuel` steps? -/
def reachB (K J : Nat) : Nat → Nat → Bool
  | 0,     x => x == J
  | f + 1, x => if x == J then true else if J < x then false else reachB K J f (T K x)

theorem reachB_sound (K J : Nat) : ∀ f x, reachB K J f x = true → Reaches K x J := by
  intro f
  induction f with
  | zero => intro x h; simp [reachB] at h; subst h; exact reaches_refl K x
  | succ f ih =>
    intro x h
    simp only [reachB] at h
    by_cases hx : x = J
    · subst hx; exact reaches_refl K x
    · have hx' : (x == J) = false := by simp [hx]
      rw [hx'] at h
      by_cases hJ : J < x
      · simp [hJ] at h
      · simp [hJ] at h
        exact reaches_trans ⟨1, rfl⟩ (ih (T K x) h)

def certB (K N J fuel : Nat) : Bool := (List.range (N + 1)).all (fun x => reachB K J fuel x)

theorem certB_sound (K N J fuel : Nat) (h : certB K N J fuel = true) :
    ∀ x, x ≤ N → Reaches K x J := by
  intro x hx
  unfold certB at h
  rw [List.all_eq_true] at h
  exact reachB_sound K J fuel x (h x (List.mem_range.mpr (by omega)))

end DR

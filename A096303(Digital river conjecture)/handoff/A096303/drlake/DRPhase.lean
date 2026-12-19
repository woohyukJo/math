/-
  A096303: pairwise reduction, the open target, and appendix F.3 (nearest-point lemma).
-/
import DRCore

namespace DR

/-! ## Pairwise reduction: merging with the orbit of 0 suffices -/

theorem common_point (K m : Nat) :
    ∀ M, (∀ x, x ≤ M → ∃ p, p < 2 ^ m ∧ Reaches K x p ∧ Reaches K 0 p) →
    ∃ J, J < 2 ^ m ∧ Reaches K 0 J ∧ ∀ x, x ≤ M → Reaches K x J := by
  intro M
  induction M with
  | zero =>
    intro h
    obtain ⟨p, hp, hx, h0⟩ := h 0 (Nat.le_refl 0)
    exact ⟨p, hp, h0, fun x hx' => by
      have : x = 0 := by omega
      subst this; exact hx⟩
  | succ M ih =>
    intro h
    obtain ⟨J, hJ, h0J, hall⟩ := ih (fun x hx => h x (by omega))
    obtain ⟨p, hp, hxp, h0p⟩ := h (M + 1) (Nat.le_refl _)
    rcases reaches_total h0J h0p with hJp | hpJ
    · refine ⟨p, hp, h0p, fun x hx => ?_⟩
      by_cases hxM : x ≤ M
      · exact reaches_trans (hall x hxM) hJp
      · have : x = M + 1 := by omega
        subst this; exact hxp
    · refine ⟨J, hJ, h0J, fun x hx => ?_⟩
      by_cases hxM : x ≤ M
      · exact hall x hxM
      · have : x = M + 1 := by omega
        subst this; exact reaches_trans hxp hpJ

/-- **The remaining open target, in its smallest form.**
    Every start 0..m+K-2 of T_K merges with the T_K-orbit of 0 strictly below 2^m. -/
def BoxMerge (K m : Nat) : Prop :=
  1 ≤ m ∧ 3 ≤ m + K ∧
    ∀ x, x ≤ m + K - 2 → ∃ p, p < 2 ^ m ∧ Reaches K x p ∧ Reaches K 0 p

theorem cert_of_boxMerge (K m : Nat) (h : BoxMerge K m) : CertK K := by
  obtain ⟨hm, h3, hb⟩ := h
  obtain ⟨J, hJ, _, hall⟩ := common_point K m (m + K - 2) hb
  have hNJ := reaches_le (hall (m + K - 2) (Nat.le_refl _))
  exact ⟨m, m + K - 2, J, hm, by omega, by omega, hNJ, hJ, hall⟩

/-- Conversely every certificate with K ≥ 2 gives a BoxMerge (with the same m). -/
theorem boxMerge_of_cert (K : Nat) (hK : 2 ≤ K) (h : CertK K) : ∃ m, BoxMerge K m := by
  obtain ⟨m0, N, J, hm0, hN1, hN, _, hJ, hc⟩ := h
  exact ⟨m0, hm0, by omega, fun x hx => ⟨J, hJ, hc x (by omega), hc 0 (by omega)⟩⟩

/-- The open target as a single proposition. -/
def OpenTarget : Prop := ∀ K0, ∃ K, K0 ≤ K ∧ ∃ m, BoxMerge K m

theorem conjecture_of_openTarget (h : OpenTarget) : ConjectureA := by
  apply conjecture_of_certificates
  intro K0
  obtain ⟨K, hK, m, hb⟩ := h K0
  exact ⟨K, hK, cert_of_boxMerge K m hb⟩

/-! ## Appendix F.3: nearest-point lemma -/

/-- p is the lower bracket of b on the T_K-orbit of x: p ∈ O(x), p ≤ b < T_K p. -/
def Bracket (K x b p : Nat) : Prop := Reaches K x p ∧ p ≤ b ∧ b < T K p

theorem T_ge (K z : Nat) : z + K ≤ T K z := by unfold T; omega

theorem iter_ge (K : Nat) : ∀ j z, z + j * K ≤ iter (T K) j z := by
  intro j
  induction j with
  | zero => intro z; simp [iter]
  | succ j ih =>
    intro z; simp only [iter]
    have h1 := ih (T K z); have h2 := T_ge K z
    rw [Nat.succ_mul]; omega

/-- (P0) brackets exist. -/
theorem bracket_exists (K x : Nat) (hpos : 1 ≤ K ∨ 1 ≤ x) :
    ∀ d b, b - x = d → x ≤ b → ∃ p, Bracket K x b p := by
  intro d
  induction d using Nat.strongRecOn generalizing x with
  | ind d ih =>
  intro b hd hxb
  by_cases h : b < T K x
  · exact ⟨x, reaches_refl K x, hxb, h⟩
  · have hgt : x < T K x := by
      rcases hpos with h1 | h1
      · unfold T; omega
      · have := s2_pos x h1; unfold T; omega
    obtain ⟨p, hp1, hp2, hp3⟩ :=
      ih (b - T K x) (by omega) (T K x) (Or.inr (by omega)) b rfl (by omega)
    exact ⟨p, reaches_trans ⟨1, rfl⟩ hp1, hp2, hp3⟩

/-- (P1) two orbits meet iff some point of the y-orbit lies on the x-orbit
    (i.e. the phase b_t - p_t vanishes). -/
theorem meet_iff_phase_zero (K x y : Nat) :
    (∃ v, Reaches K x v ∧ Reaches K y v) ↔ ∃ t, Reaches K x (iter (T K) t y) := by
  constructor
  · rintro ⟨v, hx, t, ht⟩; exact ⟨t, by rw [ht]; exact hx⟩
  · rintro ⟨t, ht⟩; exact ⟨_, ht, t, rfl⟩

/-- three or more steps from the bracket overshoot one step from b. -/
theorem overshoot (K x b p L : Nat) (hB : Bracket K x b p) (hb : s2 b ≤ L) (hp : s2 p ≤ L)
    (hK : 2 * L < K) (j : Nat) (hj : 3 ≤ j) : T K b < iter (T K) j p := by
  obtain ⟨_, _, h3⟩ := hB
  have h := iter_ge K j p
  have hjK : 3 * K ≤ j * K := Nat.mul_le_mul_right K hj
  have e1 : T K b = b + s2 b + K := rfl
  have e2 : T K p = p + s2 p + K := rfl
  rw [e2] at h3; rw [e1]; omega

/-- (P2) one-step merging is exactly an F-collision with one of the two bracket points. -/
theorem merge_next_iff (K x b p L : Nat) (hB : Bracket K x b p) (hne : p < b)
    (hb : s2 b ≤ L) (hp : s2 p ≤ L) (hK : 2 * L < K) :
    Reaches K x (T K b) ↔ (T 0 b = T 0 p ∨ T 0 b = T 0 (T K p)) := by
  have hB' := hB
  obtain ⟨hxp, hpb, hbT⟩ := hB'
  constructor
  · intro h
    rcases reaches_total hxp h with ⟨j, hj⟩ | hle
    · match j, hj with
      | 0, hj => simp [iter] at hj; have := T_ge K b; unfold T at *; omega
      | 1, hj => left; simp [iter] at hj; unfold T at *; omega
      | 2, hj => right; simp [iter] at hj; unfold T at *; omega
      | j + 3, hj =>
        have := overshoot K x b p L hB hb hp hK (j + 3) (by omega); omega
    · have := reaches_le hle; have := T_ge K b; unfold T at *; omega
  · intro h
    rcases h with h | h
    · have e : T K b = T K p := by unfold T at *; omega
      rw [e]; exact reaches_trans hxp ⟨1, rfl⟩
    · have e : T K b = T K (T K p) := by unfold T at *; omega
      rw [e]; exact reaches_trans hxp ⟨2, rfl⟩

/-- (P3) an F-collision at distance δ forces δ < s₂(z). -/
theorem collision_dist (z δ : Nat) (hδ : 1 ≤ δ) (h : T 0 z = T 0 (z + δ)) : δ + 1 ≤ s2 z := by
  have := s2_pos (z + δ) (by omega); unfold T at h; omega

/-- (P2)+(P3): a one-step merge needs a logarithmically small gap on one side. -/
theorem merge_next_small_gap (K x b p L : Nat) (hB : Bracket K x b p) (hne : p < b)
    (hb : s2 b ≤ L) (hp : s2 p ≤ L) (hK : 2 * L < K) (h : Reaches K x (T K b)) :
    (b - p) + 1 ≤ s2 p ∨ (T K p - b) + 1 ≤ s2 b := by
  have hB' := hB
  obtain ⟨_, _, hbT⟩ := hB'
  rcases (merge_next_iff K x b p L hB hne hb hp hK).mp h with h1 | h1
  · left
    have e : b = p + (b - p) := by omega
    rw [e] at h1
    exact collision_dist p (b - p) (by omega) h1.symm
  · right
    have e : T K p = b + (T K p - b) := by omega
    rw [e] at h1
    exact collision_dist b (T K p - b) (by omega) h1

/-- (P4) the bracket advances by at most two steps per step of b. -/
theorem bracket_step (K x b p L : Nat) (hB : Bracket K x b p)
    (hb : s2 b ≤ L) (hp : s2 p ≤ L) (hK : 2 * L < K) :
    ∃ j, j ≤ 2 ∧ Bracket K x (T K b) (iter (T K) j p) := by
  have hB' := hB
  obtain ⟨hxp, hpb, hbT⟩ := hB'
  have hTb := T_ge K b
  by_cases h0 : T K b < T K p
  · exact ⟨0, by omega, hxp, by simp [iter]; omega, by simpa [iter] using h0⟩
  · by_cases h1 : T K b < T K (T K p)
    · exact ⟨1, by omega, reaches_trans hxp ⟨1, rfl⟩, by simp [iter]; omega,
        by simpa [iter] using h1⟩
    · have h3 := overshoot K x b p L hB hb hp hK 3 (by omega)
      exact ⟨2, by omega, reaches_trans hxp ⟨2, rfl⟩, by simp [iter]; omega,
        by simpa [iter] using h3⟩

/-! ## The δ = 1 collision class -/

theorem s2_one : s2 1 = 1 := by have := s2_odd 0; simpa [s2_zero] using this
theorem s2_two : s2 2 = 1 := by have := s2_even 1; simpa [s2_one] using this
theorem s2_three : s2 3 = 2 := by have := s2_odd 1; simpa [s2_one] using this
theorem s2_four : s2 4 = 1 := by have := s2_even 2; simpa [s2_two] using this
theorem s2_five : s2 5 = 2 := by have := s2_odd 2; simpa [s2_two] using this
theorem s2_six : s2 6 = 2 := by have := s2_even 3; simpa [s2_three] using this
theorem s2_seven : s2 7 = 3 := by have := s2_odd 3; simpa [s2_three] using this

/-- F(z) = F(z+1) exactly when z ≡ 3 (mod 8). This is the class that kills phase 1. -/
theorem collision_one (z : Nat) : T 0 z = T 0 (z + 1) ↔ z % 8 = 3 := by
  have hd := Nat.div_add_mod z 8
  obtain ⟨q, hq⟩ : ∃ q, q = z / 8 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = z % 8 := ⟨_, rfl⟩
  rw [← hq, ← hr] at hd
  have hr8 : r < 8 := by rw [hr]; exact Nat.mod_lt _ (by omega)
  have h8 : (2:Nat) ^ 3 = 8 := by decide
  have hz : s2 z = s2 q + s2 r := by
    have := s2_prefix q 3 r (by rw [h8]; exact hr8)
    rw [h8] at this; rw [← this]; congr 1; omega
  rw [← hr]
  by_cases h7 : r = 7
  · subst h7
    have hz1 : s2 (z + 1) = s2 (q + 1) := by
      have := s2_prefix (q + 1) 3 0 (by decide)
      rw [h8, s2_zero] at this
      have e : z + 1 = (q + 1) * 8 + 0 := by omega
      rw [e, this, Nat.add_zero]
    have := s2_succ_le q
    unfold T; rw [hz, hz1, s2_seven]; omega
  · have hz1 : s2 (z + 1) = s2 q + s2 (r + 1) := by
      have := s2_prefix q 3 (r + 1) (by rw [h8]; omega)
      rw [h8] at this; rw [← this]; congr 1; omega
    unfold T; rw [hz, hz1]
    have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [s2_zero, s2_one, s2_two, s2_three, s2_four, s2_five, s2_six, s2_seven] <;> omega

/-! ## Dyadic drift: lap coordinates for K = 2^k -/

/-- For K = 2^k, a T_K-step moves from lap j to lap j+1 and applies y ↦ F(y) + s₂(j)
    to the low coordinate (as long as it does not overflow). -/
theorem T_dyadic (k j y : Nat) (h : T 0 y + s2 j < 2 ^ k) :
    T (2 ^ k) (j * 2 ^ k + y) = (j + 1) * 2 ^ k + (T 0 y + s2 j) := by
  have hy : y < 2 ^ k := by unfold T at h; omega
  unfold T
  rw [s2_prefix j k y hy, Nat.succ_mul]
  generalize j * 2 ^ k = A
  generalize 2 ^ k = B
  omega

/-- Synchronous one-step change of the gap between two T_K-orbits. -/
theorem gap_step (K z δ : Nat) : T K (z + δ) + s2 z = T K z + δ + s2 (z + δ) := by
  unfold T; omega

/-- The gap-1 law: s₂(z+1) − s₂(z) = 1 − v₂(z+1). Here it is stated through the
    trailing-ones count: if z = 2^(a+1)·w + (2^a − 1) (exactly a trailing ones),
    then s₂(z+1) + a = s₂(z) + 1. -/
theorem s2_trailing_ones (a w : Nat) :
    s2 (w * 2 ^ (a + 1) + (2 ^ a - 1) + 1) + a = s2 (w * 2 ^ (a + 1) + (2 ^ a - 1)) + 1 := by
  have hpos := Nat.two_pow_pos a
  have hp : 2 ^ (a + 1) = 2 ^ a * 2 := by rw [Nat.pow_succ]
  have hlt : 2 ^ a - 1 < 2 ^ (a + 1) := by omega
  have hlt2 : 2 ^ a < 2 ^ (a + 1) := by omega
  have e : w * 2 ^ (a + 1) + (2 ^ a - 1) + 1 = w * 2 ^ (a + 1) + 2 ^ a := by omega
  rw [e, s2_prefix w (a + 1) (2 ^ a) hlt2, s2_prefix w (a + 1) (2 ^ a - 1) hlt, s2_pow]
  have hc := s2_compl a 0 hpos
  rw [s2_zero, Nat.sub_zero] at hc
  omega

/-! ## The gap-1 transition law -/

/-- From gap 1 (lower point z, upper point z+1), the next synchronous gap is decided by z mod 8:
    even ↦ gap 2; z ≡ 1 (mod 4) ↦ gap stays 1; z ≡ 3 (mod 8) ↦ merge; z ≡ 7 (mod 8) ↦ the orbits cross. -/
theorem gap_one_law (K z : Nat) :
    (z % 2 = 0 → T K (z + 1) = T K z + 2) ∧
    (z % 4 = 1 → T K (z + 1) = T K z + 1) ∧
    (z % 8 = 3 → T K (z + 1) = T K z) ∧
    (z % 8 = 7 → T K (z + 1) + 1 ≤ T K z) := by
  have hd := Nat.div_add_mod z 8
  obtain ⟨q, hq⟩ : ∃ q, q = z / 8 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = z % 8 := ⟨_, rfl⟩
  rw [← hq, ← hr] at hd
  have hr8 : r < 8 := by rw [hr]; exact Nat.mod_lt _ (by omega)
  have h8 : (2:Nat) ^ 3 = 8 := by decide
  have hz : s2 z = s2 q + s2 r := by
    have := s2_prefix q 3 r (by rw [h8]; exact hr8)
    rw [h8] at this; rw [← this]; congr 1; omega
  have m2 : z % 2 = r % 2 := by omega
  have m4 : z % 4 = r % 4 := by omega
  rw [m2, m4, ← hr]
  by_cases h7 : r = 7
  · subst h7
    have hz1 : s2 (z + 1) = s2 (q + 1) := by
      have := s2_prefix (q + 1) 3 0 (by decide)
      rw [h8, s2_zero] at this
      have e : z + 1 = (q + 1) * 8 + 0 := by omega
      rw [e, this, Nat.add_zero]
    have := s2_succ_le q
    refine ⟨by simp, by simp, by simp, fun _ => ?_⟩
    unfold T; rw [hz, hz1, s2_seven]; omega
  · have hz1 : s2 (z + 1) = s2 q + s2 (r + 1) := by
      have := s2_prefix q 3 (r + 1) (by rw [h8]; omega)
      rw [h8] at this; rw [← this]; congr 1; omega
    unfold T; rw [hz, hz1]
    have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [s2_zero, s2_one, s2_two, s2_three, s2_four, s2_five, s2_six, s2_seven] <;> omega

/-- While the gap stays 1 (z ≡ 1 mod 4), the next lower point is T_K z, whose residue mod 8 is
    z + s₂(z) + K. Avoiding the merge class 3 (mod 8) therefore needs s₂(z) + K ≢ 3 − z (mod 8). -/
theorem gap_one_next_residue (K z : Nat) : T K z % 8 = (z % 8 + (s2 z + K) % 8) % 8 := by
  unfold T; omega

/-! ## Linearization in the high part of K -/

/-- The low accumulator u_t for K = A·2^L + B. -/
def lin (A B L x : Nat) : Nat → Nat
  | 0     => x
  | t + 1 => lin A B L x t + B + s2 (t * A + lin A B L x t / 2 ^ L) + s2 (lin A B L x t % 2 ^ L)

/-- **Linearization identity.** For K = A·2^L + B, the T_K-orbit is
    T_K^t(x) = t·A·2^L + u_t, where u_t depends on A only through the inputs
    s₂(t·A + ⌊u_t / 2^L⌋). In particular the high part of K enters every step as
    the digit sum of a multiple of A. -/
theorem linearize (A B L x : Nat) :
    ∀ t, iter (T (A * 2 ^ L + B)) t x = t * A * 2 ^ L + lin A B L x t := by
  intro t
  induction t with
  | zero => simp [iter, lin]
  | succ t ih =>
    rw [iter_succ', ih]
    simp only [lin]
    have hd := Nat.div_add_mod (lin A B L x t) (2 ^ L)
    have hlt : lin A B L x t % 2 ^ L < 2 ^ L := Nat.mod_lt _ (Nat.two_pow_pos L)
    have key : t * A * 2 ^ L + lin A B L x t =
        (t * A + lin A B L x t / 2 ^ L) * 2 ^ L + lin A B L x t % 2 ^ L := by
      rw [Nat.add_mul, Nat.mul_comm (lin A B L x t / 2 ^ L) (2 ^ L)]; omega
    have hs := s2_prefix (t * A + lin A B L x t / 2 ^ L) L (lin A B L x t % 2 ^ L) hlt
    unfold T
    rw [key, hs, ← key, Nat.succ_mul, Nat.add_mul]
    generalize t * A * 2 ^ L = X
    generalize A * 2 ^ L = Y
    omega

/-- Inside a carry-free window (u_t < 2^L) the high input is exactly s₂(t·A):
    the digit sum of the t-th multiple of A, the same for every start in the window. -/
theorem lin_window (A B L x t : Nat) (h : lin A B L x t < 2 ^ L) :
    lin A B L x (t + 1) = lin A B L x t + B + s2 (t * A) + s2 (lin A B L x t) := by
  simp only [lin]
  rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, Nat.add_zero]

/-! ## Density program, level 0: the funnel -/

/-- **Funnel lemma.** Every positive n < 2^(M+1) reaches one of the M+1 points
    2^(M+1) + o with o ≤ M. Hence the starts in [1, 2^(M+1)) split into at most M+1 classes
    by their first crossing of 2^(M+1), and starts in the same class merge. -/
theorem funnel (M n : Nat) (h1 : 1 ≤ n) (hn : n < 2 ^ (M + 1)) :
    ∃ o, o ≤ M ∧ Reaches 0 n (2 ^ (M + 1) + o) := by
  obtain ⟨u, hu, hr⟩ := entry 0 (M + 1) _ n rfl hn (Or.inr h1)
  exact ⟨u, by omega, hr⟩

/-- Two starts that cross 2^(M+1) at the same point merge. -/
theorem same_exit_merge {a b v : Nat} (ha : Reaches 0 a v) (hb : Reaches 0 b v) : Meet0 a b :=
  ⟨v, ha, hb⟩

/-- **2a (window width).** For any level v ≤ 2^m, every start 1 ≤ x < v
    first crosses v inside [v, v + m - 1]. -/
theorem crossing_window (m : Nat) : ∀ d v x, v - x = d → 1 ≤ x → x < v → v ≤ 2 ^ m →
    ∃ u, u + 1 ≤ m ∧ Reaches 0 x (v + u) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
  intro v x hd hx hxv hv
  have hs := s2_le_of_lt_pow m x (by omega)
  have hgt := T0_gt x hx
  by_cases hy : v ≤ T 0 x
  · refine ⟨T 0 x - v, ?_, ⟨1, ?_⟩⟩
    · unfold T at *; omega
    · simp only [iter]; unfold T at *; omega
  · obtain ⟨u, hu, hr⟩ := ih (v - T 0 x) (by omega) v (T 0 x) rfl (by omega) (by omega) hv
    exact ⟨u, hu, reaches_trans ⟨1, rfl⟩ hr⟩

/-- **2b (forced merge).** At every level v ≡ 4 (mod 8) the start v merges
    with v - 1 in one step (collision class z ≡ 3 mod 8). -/
theorem forced_merge (v : Nat) (h : v % 8 = 4) : Meet0 (v - 1) v := by
  have hc := (collision_one (v - 1)).2 (by omega)
  have e : v - 1 + 1 = v := by omega
  rw [e] at hc
  exact ⟨T 0 v, by rw [← hc]; exact ⟨1, rfl⟩, ⟨1, rfl⟩⟩

/-- Forced merges along an arithmetic progression: 8k+3 and 8k+4 always share
    their next point. -/
theorem forced_merge_ap (k : Nat) : Meet0 (8 * k + 3) (8 * k + 4) := by
  have := forced_merge (8 * k + 4) (by omega)
  simpa using this

/-- **Rung 2⁻ (deterministic floor).** The orbit of 1 meets every window
    [v, v + m) with 2 ≤ v ≤ 2^m. -/
theorem main_hits_window (m v : Nat) (hv : 2 ≤ v) (hvm : v ≤ 2 ^ m) :
    ∃ u, u + 1 ≤ m ∧ Reaches 0 1 (v + u) :=
  crossing_window m _ v 1 rfl (Nat.le_refl 1) (by omega) hvm

/-- Block form: inside B_M = [2^M, 2^(M+1)), each of the disjoint windows
    [2^M + k(M+1), 2^M + (k+1)(M+1)) contains a point of the 1-orbit
    (for 1 ≤ M and every k with (k+1)(M+1) ≤ 2^M). Hence the main component has
    at least ⌊2^M/(M+1)⌋ elements in B_M. -/
theorem main_block_floor (M k : Nat) (hM : 1 ≤ M) (hk : (k + 1) * (M + 1) ≤ 2 ^ M) :
    ∃ y, 2 ^ M + k * (M + 1) ≤ y ∧ y < 2 ^ M + (k + 1) * (M + 1) ∧ Reaches 0 1 y := by
  have h2 : 2 ≤ 2 ^ M := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hM; simpa using this
  have hpow : 2 ^ (M + 1) = 2 * 2 ^ M := by rw [Nat.pow_succ]; omega
  have e : (k + 1) * (M + 1) = k * (M + 1) + (M + 1) := by rw [Nat.succ_mul]
  obtain ⟨u, hu, hr⟩ := main_hits_window (M + 1) (2 ^ M + k * (M + 1)) (by omega) (by omega)
  exact ⟨_, Nat.le_add_right _ _, by omega, hr⟩

end DR

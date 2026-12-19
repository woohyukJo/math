/-
  A096303: the discrete skeleton of the natural-density route ("path H").

  The analytic heart of Theorem A (finite-time low-bit equidistribution H1, the coupling H3,
  the absorption of the Haar gap chain H4) needs measure theory and is NOT formalized here
  (core Lean, no Mathlib). What is formalized:

  * `absorb`          : the direct-absorption pattern behind H4 (§5.4): for every gap d ≥ 1
                        there is a fixed low-bit pattern (any prefix P) on which the gap
                        closes in one step.
  * `slot_identity`   : the single-coordinate control identity behind H2,
                        Δ_h(i) − Δ_{h+1}(i) = [i = j];
    `slot_embedded`   : the same identity for the two-slot A/B patterns placed inside a
                        larger number, with any prefix and any low part that does not carry.
  * `sync_persist`, `sync_block`, `theoremB_of_theoremA` : Theorem B follows from Theorem A.
  * `window_classes`, `windows_breaks`, `theoremC` : Theorem A (d = 1) implies that the number
                        of river classes meeting [1, N] is 1 + o(log N).
-/
import DRPhase

namespace DR
open Classical

/-! ## 1. Direct absorption (H4, §5.4) -/

theorem s2_pow_sub (l d : Nat) (hd : 1 ≤ d) (hl : d ≤ 2 ^ l) :
    s2 (2 ^ l - d) + s2 (d - 1) = l := by
  have h := s2_compl l (d - 1) (by omega)
  have e : 2 ^ l - 1 - (d - 1) = 2 ^ l - d := by omega
  rw [e] at h; exact h

/-- **Direct absorption.** Let d ≥ 1 and ℓ = d + 1 + s(d − 1). On every number whose low ℓ + 1
    bits are 2^ℓ − d, the two points x and x + d have the same image under F. -/
theorem absorb (d P l : Nat) (hd : 1 ≤ d) (hl : l = d + 1 + s2 (d - 1)) :
    step (P * 2 ^ (l + 1) + (2 ^ l - d) + d) = step (P * 2 ^ (l + 1) + (2 ^ l - d)) := by
  have hdl : d ≤ 2 ^ l := by
    have h1 := lt_two_pow' d
    have h2 : 2 ^ d ≤ 2 ^ l := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hc := s2_pow_sub l d hd hdl
  have hp : 2 ^ (l + 1) = 2 ^ l * 2 := by rw [Nat.pow_succ]
  have e1 : P * 2 ^ (l + 1) + (2 ^ l - d) + d = P * 2 ^ (l + 1) + 2 ^ l := by omega
  have h1 : s2 (P * 2 ^ (l + 1) + 2 ^ l) = s2 P + 1 := by
    rw [s2_prefix P (l + 1) (2 ^ l) (by omega), s2_pow]
  have h2 : s2 (P * 2 ^ (l + 1) + (2 ^ l - d)) = s2 P + s2 (2 ^ l - d) :=
    s2_prefix P (l + 1) (2 ^ l - d) (by omega)
  rw [e1]; unfold step; rw [h1, h2]; omega

/-! ## 2. Single-coordinate control (H2) -/

/-- **Slot identity.** With u_h = 2^h − 1 − j and δ(x) = s(x+1) − s(x),
    δ(u_h + i) − δ(u_{h+1} + i) = [i = j], written additively over ℕ. -/
theorem slot_identity (h i j : Nat) (hi : i < 2 ^ h) (hj : j < 2 ^ h) :
    s2 (2 ^ h - 1 - j + i + 1) + s2 (2 ^ (h + 1) - 1 - j + i)
      = s2 (2 ^ h - 1 - j + i) + s2 (2 ^ (h + 1) - 1 - j + i + 1)
        + (if i = j then 1 else 0) := by
  have hp : 2 ^ (h + 1) = 2 ^ h * 2 := by rw [Nat.pow_succ]
  have hpos : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  · -- i < j : x = 2^h - 1 - (j - i)
    rw [if_neg (by omega)]
    have ex : 2 ^ (h + 1) - 1 - j + i = 2 ^ h + (2 ^ h - 1 - j + i) := by omega
    have ex1 : 2 ^ (h + 1) - 1 - j + i + 1 = 2 ^ h + (2 ^ h - 1 - j + i + 1) := by omega
    rw [ex1, ex, s2_add_pow h _ (by omega), s2_add_pow h _ (by omega)]
    omega
  · -- i = j
    subst hij; rw [if_pos rfl]
    have e1 : 2 ^ h - 1 - i + i + 1 = 2 ^ h := by omega
    have e2 : 2 ^ (h + 1) - 1 - i + i = 2 ^ (h + 1) - 1 - 0 := by omega
    have e3 : 2 ^ h - 1 - i + i = 2 ^ h - 1 - 0 := by omega
    have e4 : 2 ^ (h + 1) - 1 - i + i + 1 = 2 ^ (h + 1) := by omega
    rw [e1, e4, e2, e3, s2_pow, s2_pow]
    have c1 := s2_compl h 0 (by omega)
    have c2 := s2_compl (h + 1) 0 (by omega)
    rw [s2_zero] at c1 c2
    omega
  · -- i > j : y = i - j - 1
    rw [if_neg (by omega)]
    have ea : 2 ^ h - 1 - j + i + 1 = 2 ^ h + (i - j) := by omega
    have eb : 2 ^ (h + 1) - 1 - j + i = 2 ^ (h + 1) + (i - j - 1) := by omega
    have ec : 2 ^ h - 1 - j + i = 2 ^ h + (i - j - 1) := by omega
    have ed : 2 ^ (h + 1) - 1 - j + i + 1 = 2 ^ (h + 1) + (i - j) := by omega
    rw [ea, ed, eb, ec, s2_add_pow h _ (by omega), s2_add_pow (h + 1) _ (by omega),
      s2_add_pow h _ (by omega), s2_add_pow (h + 1) _ (by omega)]
    omega

/-- **Two-slot patterns inside a number.** Slot width W = h + 2, a guard region of g low bits
    holding any value Lo < 2^g (so nothing carries into the slots), any prefix Hi.
    At time i the slots hold v + i·a with a = 1 in each slot:
      pattern A : (slot2, slot1) = (u_{h+1} + i,     u_h + 1 + i)
      pattern B : (slot2, slot1) = (u_{h+1} + 1 + i, u_h + i).
    The digit sums differ by exactly [i = j]: choosing A over B adds e_j to the vector S. -/
theorem slot_embedded (h i j g Hi Lo : Nat) (hi : i < 2 ^ h) (hj : j < 2 ^ h) (hLo : Lo < 2 ^ g) :
    s2 (((Hi * 2 ^ (h + 2) + (2 ^ (h + 1) - 1 - j + i)) * 2 ^ (h + 2)
          + (2 ^ h - 1 - j + i + 1)) * 2 ^ g + Lo)
      = s2 (((Hi * 2 ^ (h + 2) + (2 ^ (h + 1) - 1 - j + i + 1)) * 2 ^ (h + 2)
          + (2 ^ h - 1 - j + i)) * 2 ^ g + Lo)
        + (if i = j then 1 else 0) := by
  have hp1 : 2 ^ (h + 1) = 2 ^ h * 2 := by rw [Nat.pow_succ]
  have hp2 : 2 ^ (h + 2) = 2 ^ (h + 1) * 2 := by rw [Nat.pow_succ]
  have hpos : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  rw [s2_prefix _ g Lo hLo, s2_prefix _ g Lo hLo,
    s2_prefix _ (h + 2) _ (by omega), s2_prefix _ (h + 2) _ (by omega),
    s2_prefix _ (h + 2) _ (by omega), s2_prefix _ (h + 2) _ (by omega)]
  have := slot_identity h i j hi hj
  omega

/-! ## 3. Synchronous merging; Theorem B from Theorem A -/

/-- the rivers of a and b are at the same point at the same time -/
def Sync (a b : Nat) : Prop := ∃ t, iter step t a = iter step t b

theorem sync_persist {a b t : Nat} (h : iter step t a = iter step t b) (t' : Nat)
    (ht : t ≤ t') : iter step t' a = iter step t' b := by
  obtain ⟨k, rfl⟩ : ∃ k, t' = t + k := ⟨t' - t, by omega⟩
  rw [iter_add, iter_add, h]

theorem meet0_of_sync {a b : Nat} (h : Sync a b) : Meet0 a b := by
  obtain ⟨t, ht⟩ := h
  refine ⟨iter step t a, ⟨t, ?_⟩, ⟨t, ?_⟩⟩
  · rw [T0_eq_step]
  · rw [T0_eq_step, ht]

/-- the block n, n+1, …, n+D sits at one point at one time -/
def SyncBlock (n D : Nat) : Prop := ∃ t, ∀ j, j ≤ D → iter step t (n + j) = iter step t n

theorem syncBlock_succ {n D : Nat} (h1 : SyncBlock n D) (h2 : Sync n (n + (D + 1))) :
    SyncBlock n (D + 1) := by
  obtain ⟨t1, ht1⟩ := h1
  obtain ⟨t2, ht2⟩ := h2
  refine ⟨max t1 t2, fun j hj => ?_⟩
  by_cases hjD : j ≤ D
  · exact sync_persist (ht1 j hjD) _ (Nat.le_max_left _ _)
  · have e : j = D + 1 := by omega
    subst e
    exact (sync_persist ht2 _ (Nat.le_max_right _ _)).symm

theorem syncBlock_zero (n : Nat) : SyncBlock n 0 := by
  refine ⟨0, fun j hj => ?_⟩
  have : j = 0 := by omega
  subst this; rfl

theorem sync_block (n D : Nat) (h : ∀ j, j ≤ D → Sync n (n + j)) : SyncBlock n D := by
  induction D with
  | zero => exact syncBlock_zero n
  | succ D ih => exact syncBlock_succ (ih fun j hj => h j (by omega)) (h (D + 1) (Nat.le_refl _))

/-! ## 4. Counting -/

/-- number of x ∈ [a, a + L) with p x -/
noncomputable def cnt (p : Nat → Prop) (a : Nat) : Nat → Nat
  | 0 => 0
  | L + 1 => cnt p a L + (if p (a + L) then 1 else 0)

theorem cnt_add (p : Nat → Prop) (a L1 : Nat) :
    ∀ L2, cnt p a (L1 + L2) = cnt p a L1 + cnt p (a + L1) L2
  | 0 => rfl
  | L2 + 1 => by
    show cnt p a ((L1 + L2) + 1) = _
    simp only [cnt]
    rw [cnt_add p a L1 L2, Nat.add_assoc a L1 L2]
    omega

theorem cnt_mono_pred {p q : Nat → Prop} (hpq : ∀ x, p x → q x) (a : Nat) :
    ∀ L, cnt p a L ≤ cnt q a L
  | 0 => Nat.le_refl _
  | L + 1 => by
    simp only [cnt]
    have ih := cnt_mono_pred hpq a L
    by_cases hp : p (a + L)
    · rw [if_pos hp, if_pos (hpq _ hp)]; omega
    · rw [if_neg hp]; split <;> omega

theorem cnt_mono_len (p : Nat → Prop) (a L L' : Nat) (h : L ≤ L') : cnt p a L ≤ cnt p a L' := by
  obtain ⟨k, rfl⟩ : ∃ k, L' = L + k := ⟨L' - L, by omega⟩
  rw [cnt_add]; omega

theorem cnt_or (p q : Nat → Prop) (a : Nat) :
    ∀ L, cnt (fun x => p x ∨ q x) a L ≤ cnt p a L + cnt q a L
  | 0 => Nat.le_refl _
  | L + 1 => by
    simp only [cnt]
    have ih := cnt_or p q a L
    by_cases hp : p (a + L)
    · rw [if_pos (Or.inl hp), if_pos hp]; omega
    · by_cases hq : q (a + L)
      · rw [if_pos (Or.inr hq), if_pos hq]; omega
      · rw [if_neg (by intro h; rcases h with h | h <;> contradiction), if_neg hp, if_neg hq]
        omega

theorem cnt_sub_window (p : Nat → Prop) (a L : Nat) : cnt p a L ≤ cnt p 0 (a + L) := by
  have h := cnt_add p 0 a L
  simp only [Nat.zero_add] at h
  omega

/-- "the exceptional set of p has natural density 0" -/
def DensityZero (p : Nat → Prop) : Prop :=
  ∀ q, 1 ≤ q → ∃ N0, ∀ N, N0 ≤ N → q * cnt p 0 N ≤ N

theorem densityZero_mono {p p' : Nat → Prop} (h : ∀ x, p x → p' x) (h' : DensityZero p') :
    DensityZero p := by
  intro q hq
  obtain ⟨N0, hN0⟩ := h' q hq
  exact ⟨N0, fun N hN => Nat.le_trans (Nat.mul_le_mul_left q (cnt_mono_pred h 0 N)) (hN0 N hN)⟩

theorem densityZero_or {p p' : Nat → Prop} (h : DensityZero p) (h' : DensityZero p') :
    DensityZero (fun x => p x ∨ p' x) := by
  intro q hq
  obtain ⟨N1, h1⟩ := h (2 * q) (by omega)
  obtain ⟨N2, h2⟩ := h' (2 * q) (by omega)
  refine ⟨max N1 N2, fun N hN => ?_⟩
  have a1 := h1 N (Nat.le_trans (Nat.le_max_left _ _) hN)
  have a2 := h2 N (Nat.le_trans (Nat.le_max_right _ _) hN)
  have hor := Nat.mul_le_mul_left q (cnt_or p p' 0 N)
  rw [Nat.mul_add] at hor
  rw [Nat.mul_assoc] at a1 a2
  omega

/-- **Theorem A (statement).** For the gap d, the starts n whose rivers do not reach a common
    point at a common time have natural density 0. -/
def TheoremA (d : Nat) : Prop := DensityZero (fun n => ¬ Sync n (n + d))

/-- **Theorem B (statement).** Starts n for which n, …, n + D are not synchronized have
    natural density 0. -/
def TheoremB (D : Nat) : Prop := DensityZero (fun n => ¬ SyncBlock n D)

/-- **Theorem A ⇒ Theorem B.** -/
theorem theoremB_of_theoremA (D : Nat) (hA : ∀ d, 1 ≤ d → d ≤ D → TheoremA d) : TheoremB D := by
  induction D with
  | zero =>
    intro q _
    refine ⟨0, fun N _ => ?_⟩
    have : cnt (fun n => ¬ SyncBlock n 0) 0 N ≤ cnt (fun _ => False) 0 N :=
      cnt_mono_pred (fun n hn => hn (syncBlock_zero n)) 0 N
    have z : ∀ L, cnt (fun _ => False) 0 L = 0 := by
      intro L; induction L with
      | zero => rfl
      | succ L ih => simp only [cnt]; rw [ih]; simp
    rw [z] at this
    have : cnt (fun n => ¬ SyncBlock n 0) 0 N = 0 := by omega
    rw [this]; omega
  | succ D ih =>
    have hB := ih fun d h1 h2 => hA d h1 (by omega)
    have hAD := hA (D + 1) (by omega) (Nat.le_refl _)
    apply densityZero_mono _ (densityZero_or hB hAD)
    intro n hn
    by_cases h1 : SyncBlock n D
    · by_cases h2 : Sync n (n + (D + 1))
      · exact absurd (syncBlock_succ h1 h2) hn
      · exact Or.inr h2
    · exact Or.inl h1

/-! ## 5. River classes in a window -/

theorem meet0_refl (a : Nat) : Meet0 a a := ⟨a, reaches_refl 0 a, reaches_refl 0 a⟩

/-- a break: n and n + 1 lie in different river classes -/
def Brk (n : Nat) : Prop := ¬ Meet0 n (n + 1)

abbrev Apart : Nat → Nat → Prop := fun x y => ¬ Meet0 x y

theorem len_split {α} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length + (l.filter (fun x => !p x)).length = l.length
  | [] => rfl
  | x :: xs => by
    have ih := len_split p xs
    cases h : p x <;> simp [List.filter_cons, h] <;> omega

theorem at_most_one (z : Nat) :
    ∀ l : List Nat, l.Pairwise Apart → (∀ r ∈ l, Meet0 r z) → l.length ≤ 1
  | [] => fun _ _ => by simp
  | [_] => fun _ _ => by simp
  | r1 :: r2 :: rest => fun hp hm => by
    exfalso
    have h1 := hm r1 (by simp)
    have h2 := hm r2 (by simp)
    exact (List.pairwise_cons.1 hp).1 r2 (by simp) (meet_trans h1 (meet_symm h2))

/-- **Classes in a window.** If pairwise distinct classes (representatives l) all meet the
    window [a, a + L], then their number is at most 1 + (number of breaks in [a, a + L)). -/
theorem window_classes (a : Nat) : ∀ L (l : List Nat), l.Pairwise Apart →
    (∀ r ∈ l, ∃ i, i ≤ L ∧ Meet0 r (a + i)) → l.length ≤ cnt Brk a L + 1 := by
  intro L
  induction L with
  | zero =>
    intro l hp hm
    have := at_most_one a l hp (fun r hr => by
      obtain ⟨i, hi, hmi⟩ := hm r hr
      have : i = 0 := by omega
      subst this; simpa using hmi)
    simp only [cnt]; omega
  | succ L ih =>
    intro l hp hm
    simp only [cnt]
    by_cases hb : Brk (a + L)
    · rw [if_pos hb]
      let f : Nat → Bool := fun r => decide (∃ i, i ≤ L ∧ Meet0 r (a + i))
      have hs := len_split f l
      have h1 : (l.filter f).length ≤ cnt Brk a L + 1 :=
        ih _ (hp.sublist List.filter_sublist) (fun r hr => by
          have := (List.mem_filter.1 hr).2
          simpa [f] using this)
      have h2 : (l.filter (fun x => !f x)).length ≤ 1 :=
        at_most_one (a + (L + 1)) _ (hp.sublist List.filter_sublist) (fun r hr => by
          have hr' := List.mem_filter.1 hr
          obtain ⟨i, hi, hmi⟩ := hm r hr'.1
          have hn : ¬ ∃ i, i ≤ L ∧ Meet0 r (a + i) := by simpa [f] using hr'.2
          by_cases hiL : i ≤ L
          · exact absurd ⟨i, hiL, hmi⟩ hn
          · have : i = L + 1 := by omega
            subst this; exact hmi)
      omega
    · rw [if_neg hb]
      have hlink : Meet0 (a + L) (a + L + 1) := Classical.not_not.1 hb
      have := ih l hp (fun r hr => by
        obtain ⟨i, hi, hmi⟩ := hm r hr
        by_cases hiL : i ≤ L
        · exact ⟨i, hiL, hmi⟩
        · have : i = L + 1 := by omega
          subst this
          exact ⟨L, Nat.le_refl _, meet_trans hmi (meet_symm hlink)⟩)
      omega

/-- K disjoint windows of width m above N each see every class of [1, N]. -/
theorem windows_breaks (N m : Nat) (l : List Nat) (hp : l.Pairwise Apart)
    (hl : ∀ r ∈ l, 1 ≤ r ∧ r ≤ N) (hm : 1 ≤ m) :
    ∀ K, N + 1 + K * m ≤ 2 ^ m → K * (l.length - 1) ≤ cnt Brk (N + 1) (K * m) := by
  intro K
  induction K with
  | zero => intro _; simp
  | succ K ih =>
    intro hK
    have e : (K + 1) * m = K * m + m := Nat.succ_mul K m
    rw [e] at hK ⊢
    have ih' := ih (by omega)
    rw [cnt_add, Nat.succ_mul]
    have hw : l.length ≤ cnt Brk (N + 1 + K * m) (m - 1) + 1 :=
      window_classes (N + 1 + K * m) (m - 1) l hp (fun r hr => by
        obtain ⟨h1, h2⟩ := hl r hr
        obtain ⟨u, hu, hr⟩ := crossing_window m _ (N + 1 + K * m) r rfl h1 (by omega) (by omega)
        exact ⟨u, by omega, ⟨_, hr, reaches_refl 0 _⟩⟩)
    have hmono := cnt_mono_len Brk (N + 1 + K * m) (m - 1) m (by omega)
    omega

/-! ## 6. Theorem C -/

theorem eight_mul_le_pow : ∀ k, 8 * (k + 6) ≤ 2 ^ (k + 6)
  | 0 => by decide
  | k + 1 => by
    have ih := eight_mul_le_pow k
    have hp : 2 ^ (k + 1 + 6) = 2 ^ (k + 6) * 2 := by
      rw [show k + 1 + 6 = (k + 6) + 1 by omega, Nat.pow_succ]
    omega

theorem exists_pow_between : ∀ x, 1 ≤ x → ∃ m, x ≤ 2 ^ m ∧ 2 ^ m < 2 * x := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro hx
    by_cases h1 : x = 1
    · exact ⟨0, by subst h1; decide⟩
    · obtain ⟨m', h1', h2'⟩ := ih ((x + 1) / 2) (by omega) (by omega)
      by_cases hc : x ≤ 2 ^ m'
      · exact ⟨m', hc, by omega⟩
      · refine ⟨m' + 1, ?_, ?_⟩ <;> rw [Nat.pow_succ] <;> omega

/-- the scale m ≈ log₂(2N + 1) used for the windows -/
theorem exists_scale (N : Nat) (hN : 10 ≤ N) :
    ∃ m, 1 ≤ m ∧ 2 * N + 1 ≤ 2 ^ m ∧ 2 ^ m < 2 * (2 * N + 1) ∧ 2 * m ≤ N := by
  obtain ⟨m, h1, h2⟩ := exists_pow_between (2 * N + 1) (by omega)
  refine ⟨m, ?_, h1, h2, ?_⟩
  · by_cases hm : m = 0
    · subst hm; simp at h1; omega
    · omega
  · by_cases hm : 6 ≤ m
    · have := eight_mul_le_pow (m - 6)
      rw [show m - 6 + 6 = m by omega] at this
      omega
    · omega

/-- **Theorem C, scale form.** Assume Theorem A for d = 1. For every q there is N0 such that
    for N ≥ N0 and every admissible scale m (2N + 1 ≤ 2^m, 2m ≤ N), any family of pairwise
    distinct river classes meeting [1, N] has at most 1 + m / q members. -/
theorem theoremC_scale (hA : TheoremA 1) : ∀ q, 1 ≤ q → ∃ N0, ∀ N m, N0 ≤ N →
    1 ≤ m → 2 * N + 1 ≤ 2 ^ m → 2 * m ≤ N →
    ∀ l : List Nat, l.Pairwise Apart → (∀ r ∈ l, 1 ≤ r ∧ r ≤ N) → q * (l.length - 1) ≤ m := by
  have hB : DensityZero Brk :=
    densityZero_mono (fun n hn hs => hn (meet0_of_sync hs)) hA
  intro q hq
  obtain ⟨N0, hN0⟩ := hB (6 * q) (by omega)
  refine ⟨N0, fun N m hN hm1 hm hmN l hp hl => ?_⟩
  -- K windows of width m in [N + 1, 2N + 1)
  have hdm := Nat.div_add_mod N m
  have hmod := Nat.mod_lt N (show 0 < m by omega)
  generalize hKdef : N / m = K at hdm
  have hKm : K * m = m * K := Nat.mul_comm _ _
  have hwb := windows_breaks N m l hp hl hm1 K (by omega)
  have hsub := cnt_sub_window Brk (N + 1) (K * m)
  have hlen := cnt_mono_len Brk 0 (N + 1 + K * m) (2 * N + 1) (by omega)
  have hden := hN0 (2 * N + 1) (by omega)
  generalize hX : l.length - 1 = X at hwb ⊢
  generalize hBdef : cnt Brk 0 (2 * N + 1) = B at hlen hden
  -- K * X ≤ B and 6 q B ≤ 2N + 1, with K m > N - m ≥ N / 2
  have hKX : K * X ≤ B := by omega
  by_cases hcon : q * X ≤ m
  · exact hcon
  exfalso
  have hqX : m + 1 ≤ q * X := by omega
  have s1 : 6 * q * (K * X) ≤ 2 * N + 1 := by
    have := Nat.mul_le_mul_left (6 * q) hKX; omega
  have s2' : m * (6 * q * (K * X)) ≤ m * (2 * N + 1) := Nat.mul_le_mul_left m s1
  have e : m * (6 * q * (K * X)) = 6 * ((q * X) * (K * m)) := by
    simp only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]
  rw [e] at s2'
  have s3 : (m + 1) * (K * m) ≤ (q * X) * (K * m) := Nat.mul_le_mul_right _ hqX
  have hKm2 : N + 1 ≤ 2 * (K * m) := by omega
  have s4 : (m + 1) * (N + 1) ≤ (m + 1) * (2 * (K * m)) := Nat.mul_le_mul_left _ hKm2
  have e2 : (m + 1) * (2 * (K * m)) = 2 * ((m + 1) * (K * m)) := by
    simp only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]
  rw [e2] at s4
  have x1 : (m + 1) * (N + 1) = m * N + m + N + 1 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
  have x2 : m * (2 * N + 1) = 2 * (m * N) + m := by
    simp only [Nat.mul_add, Nat.mul_one]; rw [Nat.mul_left_comm]
  omega

/-- **Theorem C.** Assume Theorem A for d = 1. For every q, for all large N there is a scale
    m with 2N + 1 ≤ 2^m < 4N + 2 (so m = log₂ N + O(1)) such that every family of pairwise
    distinct river classes meeting [1, N] has at most 1 + m / q members.
    That is, C(N) = 1 + o(log N). -/
theorem theoremC (hA : TheoremA 1) : ∀ q, 1 ≤ q → ∃ N0, ∀ N, N0 ≤ N →
    ∃ m, 2 * N + 1 ≤ 2 ^ m ∧ 2 ^ m < 2 * (2 * N + 1) ∧
    ∀ l : List Nat, l.Pairwise Apart → (∀ r ∈ l, 1 ≤ r ∧ r ≤ N) → q * (l.length - 1) ≤ m := by
  intro q hq
  obtain ⟨N0, hN0⟩ := theoremC_scale hA q hq
  refine ⟨max N0 10, fun N hN => ?_⟩
  obtain ⟨m, hm1, hm2, hm3, hm4⟩ := exists_scale N (Nat.le_trans (Nat.le_max_right _ _) hN)
  exact ⟨m, hm2, hm3, hN0 N m (Nat.le_trans (Nat.le_max_left _ _) hN) hm1 hm2 hm4⟩

end DR

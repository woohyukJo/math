import Init

/-!
Finite concentration for graded mass bounds in BernoulliLines §2.
All counts are list counts with multiplicity. There is no equality or
finiteness requirement on the type of the entries.
-/

namespace Classification.General.GradeSum

universe u

/-- At grade p there are at most A*b^p entries. The pointwise discount
of (2*b)^p leaves a factor 2^p after summation. -/
structure Budget {α : Type u} (b A M X : Nat) (xs : List α) (grade mass : α → Nat) : Prop where
  base : 2 ≤ b
  count : ∀ p, (xs.filter (fun i => grade i == p)).length ≤ A*b^p
  price : ∀ i ∈ xs, (2*b)^(grade i) * mass i ≤ M*X

variable {α : Type u} {xs : List α} {grade mass : α → Nat}
  {b A M X P Q d L : Nat}

private theorem scaled_sum {c v : Nat} (point : ∀ i ∈ xs, c * mass i ≤ v) :
    c * (xs.map mass).sum ≤ xs.length * v := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have first := point a (.head _)
    have tail := ih (fun i hi => point i (.tail _ hi))
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.succ_mul]
    omega

private theorem split_sum {f g h : α → Bool} (xs : List α) (mass : α → Nat)
    (union : ∀ x, f x = true ↔ g x = true ∨ h x = true)
    (disjoint : ∀ x, g x = true → h x = true → False) :
    ((xs.filter f).map mass).sum =
      ((xs.filter g).map mass).sum + ((xs.filter h).map mass).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.filter_cons]
    by_cases hg : g a = true
    · rw [if_pos ((union a).mpr (.inl hg)), if_pos hg, if_neg (disjoint a hg)]
      simp only [List.map_cons, List.sum_cons, ih, Nat.add_assoc]
    by_cases hh : h a = true
    · rw [if_pos ((union a).mpr (.inr hh)), if_neg hg, if_pos hh]
      simp only [List.map_cons, List.sum_cons, ih]
      omega
    have hf : ¬ f a = true := fun he => ((union a).mp he).elim hg hh
    rw [if_neg hf, if_neg hg, if_neg hh]
    exact ih

private theorem grade_le_sum (grade : α → Nat) {i : α} (hi : i ∈ xs) :
    grade i ≤ (xs.map grade).sum := by
  induction xs with
  | nil => simp at hi
  | cons a xs ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hi with h | h
    · rw [h]
      exact Nat.le_add_right _ _
    exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

theorem Budget.slice (H : Budget b A M X xs grade mass) (p : Nat) :
    2^p * (((xs.filter (fun i => grade i == p)).map mass).sum) ≤ A*M*X := by
  let ys := xs.filter (fun i => grade i == p)
  have hcost : (2*b)^p * (ys.map mass).sum ≤ ys.length * (M*X) := by
    apply scaled_sum
    intro i hi
    obtain ⟨mem, eq⟩ := List.mem_filter.mp hi
    rw [← beq_iff_eq.mp eq]
    exact H.price i mem
  have bound := Nat.le_trans hcost (Nat.mul_le_mul_right _ (H.count p))
  rw [Nat.mul_pow] at bound
  have hb := H.base
  apply Nat.le_of_mul_le_mul_left (c := b^p) _ (Nat.pow_pos (by omega))
  calc
    _ = 2^p * b^p * (ys.map mass).sum := by unfold ys; ac_rfl
    _ ≤ A*b^p*(M*X) := bound
    _ = _ := by ac_rfl

/-- Dyadic tail bound, including grades that do not appear. -/
theorem Budget.tail (H : Budget b A M X xs grade mass) (d : Nat) :
    2^d * (((xs.filter (fun i => decide (d ≤ grade i))).map mass).sum) ≤ 2*A*M*X := by
  have aux (n d : Nat) (endpt : ∀ i ∈ xs, grade i < d+n) :
      2^d * (((xs.filter (fun i => decide (d ≤ grade i))).map mass).sum) ≤ 2*(A*M*X) := by
    induction n generalizing d with
    | zero =>
      have empty : xs.filter (fun i => decide (d ≤ grade i)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro i hi
        have := endpt i hi
        simp only [decide_eq_true_eq]
        omega
      simp [empty]
    | succ n ih =>
      have hnext := ih (d+1) (fun i hi => by have := endpt i hi; omega)
      have hnow := H.slice d
      have hsplit := split_sum (f := fun i => decide (d ≤ grade i))
        (g := fun i => grade i == d) (h := fun i => decide (d+1 ≤ grade i)) xs mass
        (fun i => by simp only [decide_eq_true_eq, beq_iff_eq]; omega)
        (fun i => by simp only [decide_eq_true_eq, beq_iff_eq]; omega)
      rw [Nat.pow_succ', Nat.mul_assoc 2] at hnext
      rw [hsplit, Nat.mul_add]
      omega
  rw [Nat.mul_assoc 2 A, Nat.mul_assoc 2 (A*M)]
  exact aux ((xs.map grade).sum + 1) d (fun i hi => by have := grade_le_sum grade hi; omega)

theorem Budget.total (H : Budget b A M X xs grade mass) :
    (xs.map mass).sum ≤ 2*A*M*X := by
  have all : xs.filter (fun i => decide (0 ≤ grade i)) = xs :=
    List.filter_eq_self.mpr (by simp)
  have h := H.tail 0
  rwa [all, Nat.pow_zero, Nat.one_mul] at h

/-- The number of entries below the cutoff is bounded independently
of the list length. -/
theorem Budget.below_count (H : Budget b A M X xs grade mass) (d : Nat) :
    (xs.filter (fun i => decide (grade i < d))).length ≤ A*b^d := by
  induction d with
  | zero =>
    rw [List.filter_eq_nil_iff.mpr (by simp : ∀ i ∈ xs, ¬ decide (grade i < 0) = true)]
    exact Nat.zero_le _
  | succ d ih =>
    have hsplit := split_sum (f := fun i => decide (grade i < d+1))
      (g := fun i => decide (grade i < d)) (h := fun i => grade i == d) xs
      (Function.const α 1)
      (fun i => by simp only [decide_eq_true_eq, beq_iff_eq]; omega)
      (fun i => by simp only [decide_eq_true_eq, beq_iff_eq]; omega)
    simp only [List.map_const, List.sum_replicate_nat, Nat.mul_one] at hsplit
    rw [hsplit, Nat.pow_succ, ← Nat.mul_assoc]
    have hcount := H.count d
    have htwo := Nat.mul_le_mul_left (A*b^d) H.base
    omega

private theorem split_at (xs : List α) (grade mass : α → Nat) (d : Nat) :
    (xs.map mass).sum =
      ((xs.filter (fun i => decide (grade i < d))).map mass).sum +
      ((xs.filter (fun i => decide (d ≤ grade i))).map mass).sum := by
  have h := split_sum (f := fun _ => true) (g := fun i => decide (grade i < d))
    (h := fun i => decide (d ≤ grade i)) xs mass
    (fun i => by simp only [decide_eq_true_eq]; exact ⟨fun _ => Nat.lt_or_ge _ _, fun _ => trivial⟩)
    (fun i => by simp only [decide_eq_true_eq]; omega)
  rwa [List.filter_eq_self.mpr (by simp : ∀ _ ∈ xs, true = true)] at h

/-- If the total is large, a suitable finite cutoff leaves at least half
the required mass in the lower grades. -/
theorem Budget.low_mass (H : Budget b A M X xs grade mass)
    (hd : 4*Q*A*M ≤ P*2^d) (high : P*X < Q * (xs.map mass).sum) :
    P*X < 2*Q * ((xs.filter (fun i => decide (grade i < d))).map mass).sum := by
  let tail := ((xs.filter (fun i => decide (d ≤ grade i))).map mass).sum
  have ht : 2*Q*tail ≤ P*X := by
    apply Nat.le_of_mul_le_mul_left (c := 2^d) _ (Nat.pow_pos (by decide))
    calc
      _ = 2*Q * (2^d * tail) := by ac_rfl
      _ ≤ 2*Q * (2*A*M*X) := Nat.mul_le_mul_left _ (H.tail d)
      _ = (4*Q*A*M)*X := by rw [show 4 = 2*2 by decide]; ac_rfl
      _ ≤ (P*2^d)*X := Nat.mul_le_mul_right _ hd
      _ = _ := by ac_rfl
  rw [split_at xs grade mass d, Nat.mul_add] at high
  rw [Nat.mul_assoc 2 Q] at ht ⊢
  unfold tail at ht
  omega

/-- Extract a substantial entry with any cutoff and loss satisfying the
two explicit inequalities. -/
theorem Budget.extract_at (H : Budget b A M X xs grade mass)
    (hd : 4*Q*A*M ≤ P*2^d) (pos : 0 < L) (hl : 2*Q*A*b^d ≤ P*L)
    (high : P*X < Q * (xs.map mass).sum) :
    ∃ i ∈ xs, grade i < d ∧ X ≤ L*mass i := by
  let ys := xs.filter (fun i => decide (grade i < d))
  apply Classical.byContradiction
  intro none
  have small : L * (ys.map mass).sum ≤ ys.length * X := by
    apply scaled_sum
    intro i hi
    obtain ⟨mem, lt⟩ := List.mem_filter.mp hi
    exact Nat.le_of_not_gt (fun gt => none ⟨i, mem, of_decide_eq_true lt, Nat.le_of_lt gt⟩)
  have hsum := Nat.le_trans small (Nat.mul_le_mul_right X (H.below_count d))
  have impossible := Nat.mul_lt_mul_of_pos_left (H.low_mass hd high) pos
  apply Nat.not_le_of_gt impossible
  calc
    _ = 2*Q * (L * (ys.map mass).sum) := by unfold ys; ac_rfl
    _ ≤ 2*Q * (A*b^d*X) := Nat.mul_le_mul_left _ hsum
    _ = 2*Q*A*b^d*X := by ac_rfl
    _ ≤ P*L*X := Nat.mul_le_mul_right _ hl
    _ = _ := by ac_rfl

def cutoff (A M P Q : Nat) := (4*Q*A*M/P).log2 + 1

def multiplier (b A P Q d : Nat) := 2*Q*A*b^d/P + 1

theorem cutoff_bound (A M Q : Nat) (hp : 0 < P) :
    4*Q*A*M ≤ P*2^(cutoff A M P Q) := by
  rw [Nat.mul_comm P]
  exact Nat.le_of_lt ((Nat.div_lt_iff_lt_mul hp).mp Nat.lt_log2_self)

theorem multiplier_bound (b A Q d : Nat) (hp : 0 < P) :
    2*Q*A*b^d ≤ P*multiplier b A P Q d := by
  rw [Nat.mul_comm P]
  exact Nat.le_of_lt ((Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _))

theorem Budget.extract (H : Budget b A M X xs grade mass)
    (hp : 0 < P) (high : P*X < Q * (xs.map mass).sum) :
    ∃ i ∈ xs, grade i < cutoff A M P Q ∧
      X ≤ multiplier b A P Q (cutoff A M P Q) * mass i :=
  H.extract_at (cutoff_bound A M Q hp) (Nat.succ_pos _)
    (multiplier_bound b A Q _ hp) high

/-- The same bounds work before choosing the type of entries, the list,
the grade and mass functions or the input mass X. -/
theorem uniform_extract (b A M P Q : Nat) (hp : 0 < P) :
    ∃ D L : Nat, 0 < D ∧ 0 < L ∧
      ∀ {α : Type u} {X : Nat} {xs : List α} {grade mass : α → Nat},
        Budget b A M X xs grade mass → P*X < Q * (xs.map mass).sum →
          ∃ i ∈ xs, grade i < D ∧ X ≤ L*mass i := by
  let D := cutoff A M P Q
  refine ⟨D, multiplier b A P Q D, Nat.succ_pos _, Nat.succ_pos _, ?_⟩
  intro α X xs grade mass H high
  exact H.extract hp high

end Classification.General.GradeSum

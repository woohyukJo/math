import Classification.General.AlignedCover
import Classification.General.AlignedPrice

/-!
Order-by-order sums and an integer Bernoulli bound for AlignedCover.
Sampling one digit deeper makes the probe interior even for a unit cell.
-/

namespace Classification.General.AlignedCover

open Mass

variable {b H h A B k m n : Nat} {c : Cell} {cs : List Cell} {z : Weight}

def orderSum (cs : List Cell) (cost : Cell → Nat) (k : Nat) :=
  ((atOrder cs k).map cost).sum

theorem split_sum (cs : List Cell) (test : Cell → Bool) (cost : Cell → Nat) :
    (cs.map cost).sum = ((cs.filter test).map cost).sum +
      ((cs.filter fun c => !test c).map cost).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases eq : test c <;> simp [List.filter, eq] <;> omega

theorem short_sum (cs : List Cell) (cost : Cell → Nat) (n : Nat) :
    ((cs.filter fun c => decide (c.order < n)).map cost).sum =
      sumLevels (orderSum cs cost) n := by
  induction n with
  | zero => rw [List.filter_eq_nil_iff.mpr (by simp), List.map_nil, List.sum_nil, sumLevels]
  | succ n ih =>
    have low : (fun c : Cell => decide (c.order < n) && decide (c.order < n+1)) =
        fun c => decide (c.order < n) := by
      funext c
      apply Bool.eq_iff_iff.mpr
      simp
      omega
    have high : (fun c : Cell => !decide (c.order < n) && decide (c.order < n+1)) =
        fun c => c.order == n := by
      funext c
      apply Bool.eq_iff_iff.mpr
      simp
      omega
    rw [split_sum _ (fun c => decide (c.order < n)), List.filter_filter,
      List.filter_filter, low, high, ih, sumLevels, orderSum]
    rfl

theorem Cover.by_order (p : Cover b H h A B cs) (cost : Cell → Nat) :
    (cs.map cost).sum = sumLevels (orderSum cs cost) h + orderSum cs cost h := by
  have s := short_sum cs cost (h+1)
  rw [List.filter_eq_self.mpr (fun c hc =>
    decide_eq_true (Nat.lt_succ_of_le (p.cells c hc).level)), sumLevels] at s
  exact s

theorem Cover.short_bound (p : Cover b H h A B cs) (hn : n ≤ h)
    {cost : Cell → Nat} {budget : Nat → Nat}
    (each : ∀ c ∈ cs, c.order < n → cost c ≤ budget c.order) :
    sumLevels (orderSum cs cost) n ≤ 2*(b-1)*sumLevels budget n := by
  rw [← sumLevels_mul]
  apply sumLevels_le
  intro k hk
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (p.count_sharp (Nat.lt_of_lt_of_le hk hn)))
  apply sum_bound
  intro c hc
  obtain ⟨mem, eq⟩ := mem_atOrder.mp hc
  rw [← eq]
  exact each c mem (by omega)

theorem Cover.top_count (p : Cover b H h A B cs) (width : B-A ≤ b^h) :
    (atOrder cs h).length ≤ 1 := by
  have ordered : (atOrder cs h).Pairwise (fun c q => c.stop b ≤ q.start) :=
    p.tiles.ordered.filter _
  have fit : (atOrder cs h).length * b^h ≤ B-A := by
    apply packing ordered
    intro c hc
    obtain ⟨mem, eq⟩ := mem_atOrder.mp hc
    exact ⟨eq, p.tiles.bounds mem⟩
  have hb := p.base
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by omega : 0 < b) (n := h))
  rw [Nat.one_mul]
  exact Nat.le_trans fit width

private theorem indicator_sum (cs : List Cell) (f : Cell → Bool) :
    (cs.map (fun c => if f c then 1 else 0)).sum = (cs.filter f).length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases eq : f c <;> simp [List.filter, eq, ih, Nat.add_comm]

/-- A selected band may contain at most n orders below the top. Only
    the selected top cells need the right-end estimate. -/
theorem Cover.band_count (p : Cover b H h A B cs) {U : Nat} {f : Cell → Bool}
    (levels : ∀ c ∈ cs, f c = true → h ≤ c.order+n)
    (near : ∀ c ∈ cs, c.order = h → f c = true → B ≤ c.start + U*b^h) :
    (cs.filter f).length ≤ 2*(b-1)*n + U := by
  let cost (c : Cell) := if f c then 1 else 0
  have eq (k : Nat) : orderSum cs cost k = ((atOrder cs k).filter f).length :=
    indicator_sum _ _
  have zero : sumLevels (orderSum cs cost) (h-n) = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply Nat.le_trans (m := sumLevels (fun _ => 0) (h-n)) _ (by simp [sumLevels_const])
    apply sumLevels_le
    intro k hk
    rw [eq, List.filter_eq_nil_iff.mpr]
    · exact Nat.le_refl _
    · intro c hc test
      obtain ⟨mem, ord⟩ := mem_atOrder.mp hc
      have := levels c mem test
      omega
  have upper : sumLevels (fun i => orderSum cs cost (h-n+i)) (h-(h-n)) ≤
      2*(b-1)*n := by
    apply Nat.le_trans (m := sumLevels (fun _ => 2*(b-1)) (h-(h-n)))
    · apply sumLevels_le
      intro i hi
      rw [eq]
      exact Nat.le_trans (List.length_filter_le _ _) (p.count_sharp (by omega))
    · rw [sumLevels_const, Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (by omega)
  have split := sumLevels_split (orderSum cs cost) (h-n) (h-(h-n))
  rw [Nat.add_sub_of_le (Nat.sub_le _ _), zero, Nat.zero_add] at split
  rw [← indicator_sum, p.by_order]
  change sumLevels (orderSum cs cost) h + orderSum cs cost h ≤ _
  rw [split, eq h]
  exact Nat.add_le_add upper (p.end_count near)

/-- If small cells cannot account for the total mass, an order at least n
    contributes a cell above the requested threshold m. -/
theorem Cover.extract (p : Cover b H h A B cs) (hn : n ≤ h)
    {cost : Cell → Nat} {budget : Nat → Nat}
    (each : ∀ c ∈ cs, c.order < n → cost c ≤ budget c.order)
    (large : 2*(b-1)*sumLevels budget n + cs.length*m < (cs.map cost).sum) :
    ∃ c ∈ cs, n ≤ c.order ∧ m < cost c := by
  have small := p.short_bound hn each
  let smallCell (c : Cell) := decide (c.order < n)
  rw [split_sum _ smallCell, show ((cs.filter smallCell).map cost).sum =
    sumLevels (orderSum cs cost) n from short_sum cs cost n] at large
  have len := Nat.mul_le_mul_right m (List.length_filter_le (fun c => !smallCell c) cs)
  have high : (cs.filter fun c => !smallCell c).length*m <
      ((cs.filter fun c => !smallCell c).map cost).sum := by omega
  obtain ⟨q, mem, big⟩ := exists_large high
  obtain ⟨hq, ord⟩ := List.mem_filter.mp mem
  exact ⟨q, hq, by simpa [smallCell] using ord, big⟩

/-- For the aligned left endpoint w use bw+b^k on the next finer grid.
    The digit sum increases by exactly one. -/
theorem Fits.probe (fit : Fits b h A B c) (hb : 2 ≤ b) :
    b*A < b*c.start+b^c.order ∧ b*c.start+b^c.order < b*B ∧
    digits b (b*c.start+b^c.order) = digits b c.start + 1 := by
  have hp : 0 < b^c.order := Nat.pow_pos (by omega)
  have first := Nat.mul_le_mul_left b fit.left
  have last := Nat.mul_le_mul_left b fit.right
  have strict := Nat.mul_lt_mul_of_pos_right (by omega : 1 < b) hp
  rw [Nat.one_mul] at strict
  rw [Cell.stop, Nat.mul_add] at last
  refine ⟨by omega, by omega, ?_⟩
  obtain ⟨a, eq⟩ := fit.aligned
  rw [Nat.mul_comm] at eq
  rw [eq, ← Nat.mul_assoc, ← Nat.succ_mul, digits_shift hb, digits_shift hb,
    digits_digit hb a 1 hb]

/-- Exclude impossible orders explicitly before evaluating the digit price. -/
def digitBudget (z : Weight) (b H m k : Nat) :=
  if m ≤ (b-1)*(H-k) then scaled z ((b-1)*(H-k)) m * (geom z b)^k else 0

theorem Cover.digit_bound (p : Cover b H h A B cs) (hz : z.Valid)
    (interior : ∀ x, b*A < x → x < b*B → m ≤ digits b x)
    (hc : c ∈ cs) :
    c.mass b (cumulative z b H) ≤ digitBudget z b H (m-1) c.order := by
  have fit := (p.cells c hc).toFits
  have last := Nat.le_trans fit.right p.top
  obtain ⟨lo, hi, probe⟩ := fit.probe p.base
  have charge := interior _ lo hi
  rw [probe] at charge
  have high := (AlignedPrice.aligned_digits p.base fit.aligned last).2
  have low : m-1 ≤ digits b c.start := by omega
  change AlignedPrice.increment z b H c.start c.order ≤ _
  rw [AlignedPrice.increment_eq p.base hz fit.aligned last, digitBudget,
    if_pos (Nat.le_trans low high)]
  exact Nat.mul_le_mul_right _ (scaled_antitone hz low high)

/-- Finite weighted form of the boundary-cell estimate. Width at most b^h
    allows a single top order term. No assertion on individual trajectories
    is made by this estimate. -/
theorem Cover.bernoulli (p : Cover b H h A B cs) (hz : z.Valid)
    (width : B-A ≤ b^h)
    (interior : ∀ x, b*A < x → x < b*B → m ≤ digits b x) :
    cumulative z b H B - cumulative z b H A ≤
      2*(b-1)*sumLevels (digitBudget z b H (m-1)) h + digitBudget z b H (m-1) h := by
  have hb : 0 < b := Nat.lt_of_lt_of_le (by decide) p.base
  rw [← p.mass (fun le last => cumulative_mono hz hb le last), p.by_order]
  refine Nat.add_le_add (p.short_bound (Nat.le_refl _) (fun _ hc _ =>
    p.digit_bound hz interior hc)) ?_
  apply Nat.le_trans (sum_bound (m := digitBudget z b H (m-1) h) ?_)
  · have le := Nat.mul_le_mul_right (digitBudget z b H (m-1) h) (p.top_count width)
    rwa [Nat.one_mul] at le
  · intro c hc
    obtain ⟨mem, eq⟩ := mem_atOrder.mp hc
    have localBound := p.digit_bound hz interior mem
    rwa [eq] at localBound

end Classification.General.AlignedCover

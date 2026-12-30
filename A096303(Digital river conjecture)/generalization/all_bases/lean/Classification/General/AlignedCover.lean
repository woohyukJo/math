import Init

/-!
Maximal aligned decomposition for BernoulliLines §2. Endpoints are
integers in the finest grid. A cell of order k has length b^k.
-/

namespace Classification.General.AlignedCover

structure Cell where
  start : Nat
  order : Nat
  deriving Repr

def Cell.stop (b : Nat) (c : Cell) := c.start + b^c.order

def Cell.mass (b : Nat) (F : Nat → Nat) (c : Cell) := F (c.stop b) - F c.start

structure Fits (b h A B : Nat) (c : Cell) : Prop where
  level : c.order ≤ h
  aligned : b^c.order ∣ c.start
  left : A ≤ c.start
  right : c.stop b ≤ B

structure Maximal (b h A B : Nat) (c : Cell) : Prop extends Fits b h A B c where
  maximal : ∀ q, Fits b h A B q → q.start ≤ c.start → c.stop b ≤ q.stop b →
    q.order ≤ c.order

/-- Consecutive cells meet at their endpoints. -/
inductive Tiles (b : Nat) : Nat → Nat → List Cell → Prop
  | nil (x) : Tiles b x x []
  | cons {c B cs} : Tiles b (c.stop b) B cs → Tiles b c.start B (c :: cs)

structure Cover (b H h A B : Nat) (cs : List Cell) : Prop where
  base : 2 ≤ b
  orders : h ≤ H
  top : B ≤ b^H
  tiles : Tiles b A B cs
  cells : ∀ c ∈ cs, Maximal b h A B c

/-- Largest allowed order at the current left endpoint. -/
def longest (b B x : Nat) : Nat → Nat
  | 0 => 0
  | h+1 =>
    if b^(h+1) ∣ x ∧ x+b^(h+1) ≤ B then h+1 else longest b B x h

def scan (b h B : Nat) : Nat → Nat → List Cell
  | 0, _ => []
  | n+1, x =>
    if x < B then
      let c : Cell := ⟨x, longest b B x h⟩
      c :: scan b h B n (c.stop b)
    else []

def cover (b h A B : Nat) := scan b h B (B-A) A

variable {b H h A B x y n k L R : Nat} {c q : Cell} {cs : List Cell}

theorem Cell.pos (hb : 0 < b) (c : Cell) : c.start < c.stop b :=
  Nat.lt_add_of_pos_right (Nat.pow_pos hb)

theorem aligned_gap {w : Nat} (hx : w ∣ x) (hy : w ∣ y) (lt : x < y) : x+w ≤ y := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  have ij : i < j :=
    Nat.lt_of_not_le fun le => Nat.not_le_of_gt lt (Nat.mul_le_mul_left _ le)
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ ij

theorem longest_spec (b h : Nat) (hx : x < B) :
    longest b B x h ≤ h ∧ b^(longest b B x h) ∣ x ∧ x+b^(longest b B x h) ≤ B ∧
    ∀ k ≤ h, b^k ∣ x → x+b^k ≤ B → k ≤ longest b B x h := by
  induction h with
  | zero => simp [longest, Nat.succ_le_of_lt hx]
  | succ h ih =>
    rw [longest]
    split
    · next ok => exact ⟨Nat.le_refl _, ok.1, ok.2, fun _ hk _ _ => hk⟩
    · next bad =>
      refine ⟨Nat.le_succ_of_le ih.1, ih.2.1, ih.2.2.1, ?_⟩
      intro k hk div last
      by_cases eq : k = h+1
      · subst k
        exact (bad ⟨div, last⟩).elim
      · exact ih.2.2.2 k (by omega) div last

/-- No allowed cell crosses the current cut. -/
def Boundary (b h A B x : Nat) : Prop :=
  ∀ c, Fits b h A B c → c.start < x → c.stop b ≤ x

theorem Boundary.next (safe : Boundary b h A B x) (hb : 0 < b)
    (left : A ≤ x) (lt : x < B) :
    Maximal b h A B ⟨x, longest b B x h⟩ := by
  obtain ⟨ord, align, last, best⟩ := longest_spec b h lt
  refine ⟨⟨ord, align, left, last⟩, ?_⟩
  intro q fit begins ends
  change q.start ≤ x at begins
  rcases Nat.lt_or_eq_of_le begins with before | eq
  · have gap := safe q fit before
    have hp := Cell.pos hb ⟨x, longest b B x h⟩
    exact False.elim (Nat.not_le_of_gt hp (Nat.le_trans ends gap))
  · apply best q.order fit.level
    · rw [← eq]
      exact fit.aligned
    · rw [← eq]
      exact fit.right

/-- An aligned cell crossing the right end of a maximal cell would
    have to be of higher order and contain that entire cell. -/
theorem Maximal.boundary (m : Maximal b h A B c) : Boundary b h A B (c.stop b) := by
  intro q fit lt
  rcases Nat.le_total q.order c.order with le | ge
  · have div := Nat.pow_dvd_pow b le
    exact aligned_gap fit.aligned (Nat.dvd_add (Nat.dvd_trans div m.aligned) div) lt
  · have start : q.start ≤ c.start := by
      apply Nat.le_of_not_gt
      intro bad
      have gap := aligned_gap m.aligned (Nat.dvd_trans (Nat.pow_dvd_pow b ge) fit.aligned) bad
      exact Nat.not_le_of_gt lt gap
    apply Nat.le_of_not_gt
    intro bad
    have eq := Nat.le_antisymm (m.maximal q fit start (Nat.le_of_lt bad)) ge
    unfold Cell.stop at bad
    rw [eq] at bad
    omega

theorem scan_spec (hb : 0 < b) (safe : Boundary b h A B x)
    (left : A ≤ x) (right : x ≤ B) (fuel : B-x ≤ n) :
    Tiles b x B (scan b h B n x) ∧
    ∀ c ∈ scan b h B n x, Maximal b h A B c := by
  induction n generalizing x with
  | zero =>
    have eq : x = B := by omega
    subst x
    exact ⟨.nil _, by simp [scan]⟩
  | succ n ih =>
    rw [scan]
    split
    · next lt =>
      let c : Cell := ⟨x, longest b B x h⟩
      have current : Maximal b h A B c := safe.next hb left lt
      have pos : x < c.stop b := Cell.pos hb c
      obtain ⟨tiles, cells⟩ := ih current.boundary (by omega) current.right (by omega)
      refine ⟨Tiles.cons (c := c) tiles, ?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with eq | inside
      · rw [eq]
        exact current
      · exact cells q inside
    · next endPoint =>
      have eq : x = B := by omega
      subst x
      exact ⟨.nil _, by simp⟩

theorem cover_spec (hb : 2 ≤ b) (hh : h ≤ H) (ab : A ≤ B) (top : B ≤ b^H) :
    Cover b H h A B (cover b h A B) := by
  have safe : Boundary b h A B A :=
    fun _ fit lt => False.elim (Nat.not_le_of_gt lt fit.left)
  have spec := scan_spec (by omega : 0 < b) safe (Nat.le_refl _) ab (Nat.le_refl _)
  exact ⟨hb, hh, top, spec.1, spec.2⟩

theorem Tiles.le (path : Tiles b A B cs) : A ≤ B := by
  induction path with
  | nil => exact Nat.le_refl _
  | cons _ ih => exact Nat.le_trans (Nat.le_add_right _ _) ih

theorem Tiles.bounds (path : Tiles b A B cs) (hc : c ∈ cs) :
    A ≤ c.start ∧ c.stop b ≤ B := by
  induction path with
  | nil => exact (List.not_mem_nil hc).elim
  | cons rest ih =>
    rcases List.mem_cons.mp hc with rfl | mem
    · exact ⟨Nat.le_refl _, rest.le⟩
    · exact ⟨Nat.le_trans (Nat.le_add_right _ _) (ih mem).1, (ih mem).2⟩

theorem Tiles.ordered (path : Tiles b A B cs) :
    cs.Pairwise (fun c q => c.stop b ≤ q.start) := by
  induction path with
  | nil => exact .nil
  | cons rest ih => exact List.pairwise_cons.mpr ⟨fun _ h => (rest.bounds h).1, ih⟩

theorem Tiles.unique (path : Tiles b A B cs) (left : A ≤ x) (right : x < B) :
    ∃ c ∈ cs, c.start ≤ x ∧ x < c.stop b ∧
      ∀ q ∈ cs, q.start ≤ x → x < q.stop b → q = c := by
  induction path with
  | nil => omega
  | @cons c _ _ rest ih =>
    by_cases before : x < c.stop b
    · refine ⟨c, .head _, left, before, ?_⟩
      intro q hq l _
      rcases List.mem_cons.mp hq with eq | mem
      · exact eq
      · have := (rest.bounds mem).1
        omega
    · obtain ⟨q, hq, l, r, only⟩ := ih (Nat.le_of_not_gt before) right
      refine ⟨q, .tail _ hq, l, r, ?_⟩
      intro z hz zl zr
      rcases List.mem_cons.mp hz with rfl | mem
      · exact (before zr).elim
      · exact only _ mem zl zr

theorem Tiles.endpoints (path : Tiles b A B cs) (ne : A < B) :
    (∃ c ∈ cs, c.start = A) ∧ (∃ c ∈ cs, c.stop b = B) := by
  obtain ⟨p, hp, l, _, _⟩ := path.unique (Nat.le_refl A) ne
  obtain ⟨q, hq, _, r, _⟩ := path.unique (by omega : A ≤ B-1) (by omega)
  have := (path.bounds hp).1
  have := (path.bounds hq).2
  exact ⟨⟨p, hp, by omega⟩, ⟨q, hq, by omega⟩⟩

/-- No values of F outside the given interval are used. -/
theorem Tiles.mass (path : Tiles b A B cs) {F : Nat → Nat}
    (mono : ∀ x y, A ≤ x → x ≤ y → y ≤ B → F x ≤ F y) :
    (cs.map (Cell.mass b F)).sum = F B - F A := by
  induction path with
  | nil => simp
  | @cons c B _ rest ih =>
    have step : c.start ≤ c.stop b := Nat.le_add_right _ _
    have first := mono _ _ (Nat.le_refl _) step rest.le
    have last := mono _ _ step rest.le (Nat.le_refl _)
    rw [List.map_cons, List.sum_cons, Cell.mass,
      ih (fun _ _ hx hxy hy => mono _ _ (Nat.le_trans step hx) hxy hy)]
    omega

theorem Cover.mass (p : Cover b H h A B cs) {F : Nat → Nat}
    (mono : ∀ {x y}, x ≤ y → y ≤ b^H → F x ≤ F y) :
    (cs.map (Cell.mass b F)).sum = F B - F A :=
  p.tiles.mass (fun _ _ _ hxy hy => mono hxy (Nat.le_trans hy p.top))

theorem Cover.width (p : Cover b H h A B cs) :
    (cs.map (fun c => b^c.order)).sum = B-A := by
  have eq : Cell.mass b id = fun c => b^c.order := by
    funext c
    simp [Cell.mass, Cell.stop, Nat.add_sub_cancel_left]
  simpa only [eq, id_eq] using p.tiles.mass (F := id) (fun _ _ _ le _ => le)

def Cell.parent (b : Nat) (c : Cell) : Cell :=
  ⟨c.start / b^(c.order+1) * b^(c.order+1), c.order+1⟩

theorem Fits.parent (fit : Fits b h A B c) (hb : 0 < b) :
    (c.parent b).start ≤ c.start ∧ c.stop b ≤ (c.parent b).stop b ∧
    b^(c.parent b).order ∣ (c.parent b).start := by
  have inParent : c.start < (c.parent b).stop b := by
    have hm := Nat.mod_lt c.start (Nat.pow_pos hb (n := c.order+1))
    have hd := Nat.div_add_mod c.start (b^(c.order+1))
    rw [Nat.mul_comm] at hd
    simp only [Cell.stop, Cell.parent]
    omega
  have div : b^(c.parent b).order ∣ (c.parent b).start := Nat.dvd_mul_left _ _
  have low : b^c.order ∣ b^(c.parent b).order := Nat.pow_dvd_pow b (Nat.le_succ _)
  exact ⟨Nat.div_mul_le_self _ _,
    aligned_gap fit.aligned (Nat.dvd_add (Nat.dvd_trans low div) low) inParent, div⟩

theorem Maximal.spill (m : Maximal b h A B c) (hb : 0 < b) (small : c.order < h) :
    (c.parent b).start < A ∨ B < (c.parent b).stop b := by
  obtain ⟨left, right, div⟩ := m.toFits.parent hb
  by_cases low : (c.parent b).start < A
  · exact Or.inl low
  · apply Or.inr
    apply Nat.lt_of_not_le
    intro high
    have fit : Fits b h A B (c.parent b) := ⟨small, div, Nat.le_of_not_gt low, high⟩
    exact Nat.not_succ_le_self _ (m.maximal _ fit left right)

theorem Maximal.band (m : Maximal b h A B c) (hb : 0 < b) (small : c.order < h) :
    c.stop b < A+b^(c.order+1) ∨ B < c.start+b^(c.order+1) := by
  obtain ⟨left, right, _⟩ := m.toFits.parent hb
  rcases m.spill hb small with lo | hi
  · exact Or.inl (Nat.lt_of_le_of_lt right (Nat.add_lt_add_right lo _))
  · exact Or.inr (Nat.lt_of_lt_of_le hi (Nat.add_le_add_right left _))

/-- A subsequence of disjoint equal-sized cells fits in its bounding band. -/
theorem packing (ordered : cs.Pairwise (fun c q => c.stop b ≤ q.start))
    (band : ∀ c ∈ cs, c.order = k ∧ L ≤ c.start ∧ c.stop b ≤ R) :
    cs.length * b^k ≤ R-L := by
  induction cs generalizing L with
  | nil => simp
  | cons c tail ih =>
    obtain ⟨left, rest⟩ := List.pairwise_cons.mp ordered
    obtain ⟨eq, lo, hi⟩ := band c (.head _)
    have later := ih rest (L := c.stop b) (fun q hq =>
      ⟨(band q (.tail c hq)).1, left q hq, (band q (.tail c hq)).2.2⟩)
    rw [List.length_cons, Nat.succ_mul]
    unfold Cell.stop at later hi
    rw [eq] at later hi
    omega

private theorem filter_split {α : Type} (xs : List α) (test : α → Bool) :
    xs.length = (xs.filter test).length + (xs.filter (fun x => !test x)).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases eq : test x <;> simp [List.filter, eq] <;> omega

def atOrder (cs : List Cell) (k : Nat) := cs.filter (fun c => c.order == k)

theorem mem_atOrder : c ∈ atOrder cs k ↔ c ∈ cs ∧ c.order = k := by
  simp [atOrder]

private theorem less_than_b (le : n*b^k ≤ y) (hy : y < b^(k+1)) :
    n < b := by
  rw [Nat.pow_succ'] at hy
  apply Nat.lt_of_not_le
  intro bad
  exact Nat.not_le_of_gt hy (Nat.le_trans (Nat.mul_le_mul_right _ bad) le)

/-- Each boundary contributes strictly fewer than b cells of order k < h.
    The top order h is unrestricted. -/
theorem Cover.count_sharp (p : Cover b H h A B cs) (hk : k < h) :
    (atOrder cs k).length ≤ 2*(b-1) := by
  have hb : 0 < b := Nat.lt_of_lt_of_le (by decide) p.base
  have pow : 0 < b^(k+1) := Nat.pow_pos hb
  let edge (c : Cell) := decide (c.stop b < A+b^(k+1))
  have ord : (atOrder cs k).Pairwise (fun c q => c.stop b ≤ q.start) :=
    p.tiles.ordered.filter _
  have left : ((atOrder cs k).filter edge).length < b := by
    apply less_than_b (k := k) (y := A+b^(k+1)-1-A) _ (by omega)
    apply packing (ord.filter edge)
    intro c hc
    obtain ⟨mem, test⟩ := List.mem_filter.mp hc
    obtain ⟨mem, eq⟩ := mem_atOrder.mp mem
    have lt := of_decide_eq_true test
    exact ⟨eq, (p.cells c mem).left, by omega⟩
  have right : ((atOrder cs k).filter fun c => !edge c).length < b := by
    apply less_than_b (k := k) (y := B-(B+1-b^(k+1))) _ (by omega)
    apply packing (ord.filter (fun c => !edge c))
    intro c hc
    obtain ⟨mem, test⟩ := List.mem_filter.mp hc
    obtain ⟨mem, eq⟩ := mem_atOrder.mp mem
    have side := (p.cells c mem).band hb (by omega)
    rw [eq] at side
    have notLeft : ¬c.stop b < A+b^(k+1) := by simpa [edge] using test
    exact ⟨eq, by omega, (p.cells c mem).right⟩
  rw [filter_split (atOrder cs k) edge]
  omega

theorem Cover.count (p : Cover b H h A B cs) (hk : k < h) :
    (atOrder cs k).length ≤ 2*b := by
  have := p.count_sharp hk
  omega

theorem Cover.countP (p : Cover b H h A B cs) (hk : k < h) :
    cs.countP (fun c => c.order == k) ≤ 2*b := by
  rw [List.countP_eq_length_filter]
  exact p.count hk

/-- Any selected order-k cells lying within U of their own widths of B
    number at most U. This also applies at the maximal order h. -/
theorem Cover.end_count_order (p : Cover b H h A B cs) {U : Nat} {f : Cell → Bool}
    (near : ∀ c ∈ cs, c.order = k → f c = true → B ≤ c.start + U*b^k) :
    ((atOrder cs k).filter f).length ≤ U := by
  have ordered : (atOrder cs k).Pairwise (fun c q => c.stop b ≤ q.start) :=
    p.tiles.ordered.filter _
  have fit : ((atOrder cs k).filter f).length * b^k ≤ B-(B-U*b^k) := by
    apply packing (ordered.filter f)
    intro c hc
    obtain ⟨mem, test⟩ := List.mem_filter.mp hc
    obtain ⟨mem, eq⟩ := mem_atOrder.mp mem
    have := near c mem eq test
    exact ⟨eq, by omega, (p.cells c mem).right⟩
  have hb := p.base
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans fit (by omega : B-(B-U*b^k) ≤ U*b^k))
    (Nat.pow_pos (by omega))

theorem Cover.end_count (p : Cover b H h A B cs) {U : Nat} {f : Cell → Bool}
    (near : ∀ c ∈ cs, c.order = h → f c = true → B ≤ c.start + U*b^h) :
    ((atOrder cs h).filter f).length ≤ U :=
  p.end_count_order near

theorem Cover.end_filter (p : Cover b H h A B cs) (U : Nat) (f : Cell → Bool) :
    ((atOrder cs h).filter fun c => f c && decide (B ≤ c.start + U*b^h)).length ≤ U :=
  p.end_count fun _ _ _ test => of_decide_eq_true (Bool.and_eq_true_iff.mp test).2

theorem Cover.nodup (p : Cover b H h A B cs) : cs.Nodup := by
  have hb : 0 < b := Nat.lt_of_lt_of_le (by decide) p.base
  rw [List.Nodup]
  apply p.tiles.ordered.imp
  intro c q endLe eq
  subst q
  exact Nat.not_le_of_gt (Cell.pos hb c) endLe

/-- Every maximal aligned interval in the original grid occurs in the list. -/
theorem Cover.mem_iff (p : Cover b H h A B cs) : c ∈ cs ↔ Maximal b h A B c := by
  refine ⟨p.cells c, ?_⟩
  intro m
  have hb : 0 < b := Nat.lt_of_lt_of_le (by decide) p.base
  obtain ⟨q, hq, left, right, _⟩ :=
    p.tiles.unique m.left (Nat.lt_of_lt_of_le (Cell.pos hb c) m.right)
  have n := p.cells q hq
  have eq : c.order = q.order := by
    rcases Nat.le_total c.order q.order with le | le
    · have div := Nat.pow_dvd_pow b le
      have edge := aligned_gap m.aligned (Nat.dvd_add (Nat.dvd_trans div n.aligned) div) right
      exact Nat.le_antisymm le (m.maximal _ n.toFits left edge)
    · have start : c.start ≤ q.start := by
        apply Nat.le_of_not_gt
        intro bad
        have gap := aligned_gap n.aligned (Nat.dvd_trans (Nat.pow_dvd_pow b le) m.aligned) bad
        exact Nat.not_le_of_gt right gap
      have edge : q.stop b ≤ c.stop b :=
        Nat.add_le_add left (Nat.pow_le_pow_right hb le)
      exact Nat.le_antisymm (n.maximal _ m.toFits start edge) le
  have start : c.start = q.start := by
    apply Nat.le_antisymm _ left
    apply Nat.le_of_not_gt
    intro bad
    have div := m.aligned
    rw [eq] at div
    exact Nat.not_le_of_gt right (aligned_gap n.aligned div bad)
  have same : c = q := by
    cases c
    cases q
    simp_all only [Cell.mk.injEq]
  exact same.symm ▸ hq

theorem sum_bound {α : Type} {xs : List α} {f : α → Nat} {m : Nat}
    (bound : ∀ x ∈ xs, f x ≤ m) : (xs.map f).sum ≤ xs.length*m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm _ m]
    exact Nat.add_le_add (bound x (.head _)) (ih (fun y h => bound y (.tail _ h)))

theorem exists_large {α : Type} {xs : List α} {f : α → Nat} {m : Nat}
    (large : xs.length*m < (xs.map f).sum) : ∃ x ∈ xs, m < f x := by
  apply Classical.byContradiction
  intro none
  exact Nat.not_le_of_gt large (sum_bound fun x hx =>
    Nat.le_of_not_gt fun lt => none ⟨x, hx, lt⟩)

theorem Cover.large (p : Cover b H h A B cs) {F : Nat → Nat} {m : Nat}
    (mono : ∀ {x y}, x ≤ y → y ≤ b^H → F x ≤ F y)
    (large : cs.length*m < F B-F A) : ∃ c ∈ cs, m < c.mass b F := by
  rw [← p.mass mono] at large
  exact exists_large large

theorem Cover.positive (p : Cover b H h A B cs) {F : Nat → Nat}
    (mono : ∀ {x y}, x ≤ y → y ≤ b^H → F x ≤ F y) (pos : F A < F B) :
    ∃ c ∈ cs, 0 < c.mass b F :=
  p.large mono (by rw [Nat.mul_zero]; omega)

end Classification.General.AlignedCover

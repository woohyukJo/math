import Init

/-!
The backward recursion of FiniteEntrance, Section 1. Groups are in doubling
order and the group index refers to the input of the last hold. Block numbers
are the physical numbers, including 2 for the first column.
-/

namespace Classification.General.Obstruction

abbrev Column := List (List Nat)

/-- One row of the certificate. The two lists have one entry per group. -/
structure Table where
  second : Column
  later : Column

def WellFormed (t : Table) : Prop :=
  0 < t.second.length ∧ t.later.length = t.second.length

/-- Reading outside a column gives no witnesses. -/
def entries (c : Column) (i : Nat) : List Nat := c[i]?.getD []

def nextGroup (t : Table) (i : Nat) := (i+1) % t.second.length

def labels (t : Table) (j i : Nat) :=
  entries (if j = 2 then t.second else t.later) i

def rotate : Column → Column
  | [] => []
  | a :: l => l ++ [a]

/-- Test (1) directly. No sorting, uniqueness or dummy label convention is
    needed for this test. -/
def keep (tags after : List Nat) : List Nat :=
  tags.filter fun a => after.any fun a' => decide (a ≤ a'+1)

def step (t : Table) (c : Column) : Column :=
  List.zipWith keep t.later (rotate c)

def column (t : Table) : Nat → Column
  | 0 => []
  | 1 => []
  | 2 => t.second
  | j+3 => step t (column t (j+2))

def empty (c : Column) : Bool := c.all List.isEmpty

/-- Check the dimensions and that J is the first empty column. -/
def check (t : Table) (J : Nat) : Bool :=
  decide (0 < t.second.length) && (t.later.length == t.second.length) &&
    decide (2 ≤ J) && empty (column t J) &&
    (J == 2 || !empty (column t (J-1)))

/-- A chain begins in block j at group i with label a, and ends at block 2.
    The constructor for a new block only consults the original label lists. -/
inductive Chain (t : Table) : Nat → Nat → Nat → Prop
  | two {i a} : a ∈ entries t.second i → Chain t 2 i a
  | extend {j i a a'} : a ∈ entries t.later i →
      Chain t (j+2) (nextGroup t i) a' → a ≤ a'+1 → Chain t (j+3) i a

variable {t : Table} {c : Column} {J j i a : Nat}

theorem lt_length_of_mem (h : a ∈ entries c i) : i < c.length := by
  by_cases hi : i < c.length
  · exact hi
  · simp [entries, List.getElem?_eq_none (Nat.le_of_not_gt hi)] at h

theorem length_rotate (c : Column) : (rotate c).length = c.length := by
  cases c <;> simp [rotate]

theorem entries_rotate (hi : i < c.length) :
    entries (rotate c) i = entries c ((i+1) % c.length) := by
  cases c with
  | nil => simp at hi
  | cons a l =>
    simp only [List.length_cons] at hi
    simp only [entries, rotate, List.length_cons]
    by_cases h : i < l.length
    · rw [List.getElem?_append_left h, Nat.mod_eq_of_lt (Nat.succ_lt_succ h),
          List.getElem?_cons_succ]
    · have eq : i = l.length := by omega
      subst i
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, Nat.mod_self]
      rfl

theorem length_column (ht : WellFormed t) (hj : 2 ≤ j) :
    (column t j).length = t.second.length := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  clear hj
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [column, step, List.length_zipWith, length_rotate, ht.2, ih, Nat.min_self]

theorem mem_step_iff (ht : WellFormed t) (hc : c.length = t.second.length) :
    a ∈ entries (step t c) i ↔
      a ∈ entries t.later i ∧ ∃ a', a' ∈ entries c (nextGroup t i) ∧ a ≤ a'+1 := by
  by_cases hi : i < t.second.length
  · have hl : i < t.later.length := ht.2.symm ▸ hi
    have hrot : i < (rotate c).length := by rw [length_rotate, hc]; exact hi
    have eq : entries (step t c) i = keep (entries t.later i) (entries (rotate c) i) := by
      simp only [entries, step, List.getElem?_zipWith, List.getElem?_eq_getElem hl,
        List.getElem?_eq_getElem hrot]
      rfl
    rw [eq, entries_rotate (by rw [hc]; exact hi), hc]
    simp [keep, nextGroup]
  · have hl : t.later.length ≤ i := by rw [ht.2]; omega
    have hs : (step t c).length ≤ i := by
      rw [step, List.length_zipWith]
      exact Nat.le_trans (Nat.min_le_left _ _) hl
    simp [entries, List.getElem?_eq_none hl, List.getElem?_eq_none hs]

theorem mem_succ_iff (ht : WellFormed t) (hj : 2 ≤ j) :
    a ∈ entries (column t (j+1)) i ↔
      a ∈ entries t.later i ∧
      ∃ a', a' ∈ entries (column t j) (nextGroup t i) ∧ a ≤ a'+1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [column]
  exact mem_step_iff ht (length_column ht (by omega))

/-- Both directions of the recursion, including any wrap in the group index. -/
theorem mem_column_iff (ht : WellFormed t) (hj : 2 ≤ j) :
    a ∈ entries (column t j) i ↔ Chain t j i a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  clear hj
  induction k generalizing i a with
  | zero =>
    constructor
    · exact Chain.two
    · intro h
      cases h with | two ha => exact ha
  | succ k ih =>
    rw [show k.succ + 2 = (k+2)+1 from rfl, mem_succ_iff ht (by omega)]
    constructor
    · rintro ⟨ha, a', ha', le⟩
      exact .extend ha (ih.mp ha') le
    · intro h
      cases h with
      | extend ha rest le => exact ⟨ha, _, ih.mpr rest, le⟩

theorem empty_iff : empty c = true ↔ ∀ i a, a ∉ entries c i := by
  rw [empty, List.all_eq_true]
  constructor
  · intro h i a ha
    have hi := lt_length_of_mem ha
    have hx := List.isEmpty_iff.mp (h _ (List.getElem_mem hi))
    simp [entries, List.getElem?_eq_getElem hi, hx] at ha
  · intro h l hl
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hl
    apply List.isEmpty_iff.mpr
    apply List.eq_nil_iff_forall_not_mem.mpr
    simpa [entries, List.getElem?_eq_getElem hi] using h i

theorem empty_column_iff (ht : WellFormed t) (hj : 2 ≤ j) :
    empty (column t j) = true ↔ ∀ i a, ¬Chain t j i a := by
  simp only [empty_iff, mem_column_iff ht hj]

theorem nonempty_column_iff (ht : WellFormed t) (hj : 2 ≤ j) :
    empty (column t j) = false ↔ ∃ i a, Chain t j i a := by
  rw [empty, List.all_eq_false]
  constructor
  · rintro ⟨l, hl, hn⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hl
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (fun h => hn (List.isEmpty_iff.mpr h))
    exact ⟨i, a, (mem_column_iff ht hj).mp
      (by simpa [entries, List.getElem?_eq_getElem hi] using ha)⟩
  · rintro ⟨i, a, chain⟩
    have ha := (mem_column_iff ht hj).mpr chain
    have hi := lt_length_of_mem ha
    refine ⟨_, List.getElem_mem hi, fun hn => ?_⟩
    simp [entries, List.getElem?_eq_getElem hi, List.isEmpty_iff.mp hn] at ha

/-- Discard the earliest holds of a chain. Thus a nonempty column at J−1
    certifies nonemptiness in every block from 2 through J−1. -/
theorem Chain.suffix {k : Nat} (h : Chain t j i a) (hk : 2 ≤ k) (hkj : k ≤ j) :
    ∃ u v, Chain t k u v := by
  induction h with
  | two ha =>
    have : k = 2 := by omega
    subst k
    exact ⟨_, _, .two ha⟩
  | @extend n _ _ _ ha rest le ih =>
    by_cases eq : k = n+3
    · subst k
      exact ⟨_, _, .extend ha rest le⟩
    · exact ih (by omega)

structure FirstEmpty (t : Table) (J : Nat) : Prop where
  shape : WellFormed t
  start : 2 ≤ J
  terminal : ∀ i a, ¬Chain t J i a
  before : ∀ j, 2 ≤ j → j < J → ∃ i a, Chain t j i a

theorem check_iff : check t J = true ↔ FirstEmpty t J := by
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨⟨ht, hJ⟩, hlast⟩, hp⟩
    refine ⟨ht, hJ, (empty_column_iff ht hJ).mp hlast, ?_⟩
    intro k hk hlt
    rcases hp with heq | hp
    · omega
    · obtain ⟨_, _, chain⟩ := (nonempty_column_iff ht (by omega : 2 ≤ J-1)).mp hp
      exact chain.suffix hk (by omega)
  · intro h
    refine ⟨⟨⟨h.shape, h.start⟩, (empty_column_iff h.shape h.start).mpr h.terminal⟩, ?_⟩
    by_cases heq : J = 2
    · exact Or.inl heq
    · have := h.start
      exact Or.inr ((nonempty_column_iff h.shape (by omega : 2 ≤ J-1)).mpr
        (h.before _ (by omega) (by omega)))

theorem check_sound (h : check t J = true) : ∀ i a, ¬Chain t J i a :=
  (check_iff.mp h).terminal

theorem no_chain_from (h : check t J = true) (hj : J ≤ j) (hc : Chain t j i a) :
    False := by
  obtain ⟨_, _, tail⟩ := hc.suffix (check_iff.mp h).start hj
  exact check_sound h _ _ tail

/-!
Physical input for one path. A bad arrival into block j−1 forces a last
hold in j. The time exclusion on a surviving value in j gives a bad arrival
into j and compatibility with any preceding obstruction in j+1, typically
by proving that the hold in j is unique. No such exclusion is used at J.
-/

structure Passage (t : Table) (J : Nat) (Bad : Nat → Prop)
    (Hold : Nat → Nat → Nat → Prop) : Prop where
  obstruct : ∀ j, 2 ≤ j → j ≤ J → Bad (j-1) →
    ∃ i a, Hold j i a ∧ a ∈ labels t j i
  transfer : ∀ j i a, 2 ≤ j → j < J → Hold j i a → a ∈ entries (column t j) i →
    Bad j ∧ ∀ k b, Hold (j+1) k b → nextGroup t k = i ∧ b ≤ a+1

variable {Bad : Nat → Prop} {Hold : Nat → Nat → Nat → Prop}

theorem Passage.chain (p : Passage t J Bad Hold) (ht : WellFormed t) (miss : Bad 1)
    (hj : 2 ≤ j) (hjJ : j ≤ J) : ∃ i a, Hold j i a ∧ Chain t j i a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  clear hj
  induction k with
  | zero =>
    obtain ⟨i, a, hold, ha⟩ := p.obstruct 2 (by decide) hjJ miss
    exact ⟨i, a, hold, .two (by simpa [labels] using ha)⟩
  | succ k ih =>
    obtain ⟨i, a, hold, hc⟩ := ih (by omega)
    have h2 : 2 ≤ k+2 := by omega
    obtain ⟨bad, link⟩ :=
      p.transfer _ _ _ h2 (by omega) hold ((mem_column_iff ht h2).mpr hc)
    obtain ⟨u, v, prev, hv⟩ := p.obstruct (k+3) (by omega) hjJ bad
    obtain ⟨eq, le⟩ := link u v prev
    subst i
    have ne : k+3 ≠ 2 := by omega
    exact ⟨u, v, prev, .extend (by simpa [labels, ne] using hv) hc le⟩

/-- A checked table excludes bad arrivals into block one on every path
    satisfying the two physical implications in `Passage`. -/
theorem entrance (h : check t J = true) (p : Passage t J Bad Hold) : ¬Bad 1 := by
  intro miss
  have c := check_iff.mp h
  obtain ⟨i, a, _, hc⟩ := p.chain c.shape miss c.start (Nat.le_refl J)
  exact c.terminal i a hc

end Classification.General.Obstruction

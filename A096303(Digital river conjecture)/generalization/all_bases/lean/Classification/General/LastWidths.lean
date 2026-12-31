import Classification.General.ZeroAfter

/-!
The widths at the two final blocks. All groups use the same coefficient
C. For wider left entrances it suffices to have early exit at C-1 on
one of the next two groups. The number of groups is fixed before the
height is chosen, so the resulting cutoff is uniform.
-/

namespace Classification.General.Physical

open Launch FiniteEntrance

variable {r : Obstruction.Row} {D : Requests.Data} {F : Data r D}
  {h j i g N I M : Nat}

/-- Give one of three justifications for the first left width.
The two lower-coefficient alternatives use one or two doublings,
respectively. These can reach the same group on a short cycle. -/
def WidthChoice (r : Obstruction.Row) (w i : Nat) (low : Nat → Prop) : Prop :=
  let k := Obstruction.nextGroup r.table i
  w ≤ 1 ∨ (w ≤ 2 ∧ low k) ∨ low (Obstruction.nextGroup r.table k)

/-- Comparison assumptions independent of placement and height. -/
structure Launches (F : Data r D) : Prop where
  common : Early r.b D.C (AllPhases r)
  feed : Feed F
  below : ∀ j, 1 ≤ j → j < r.J → ∀ g < r.groups, F.left j g ≤ maxLeft r D j
  first : ∀ i < r.groups, WidthChoice r (F.left 1 i) i
    (fun g => Early r.b (D.C-1) (Matched.Group r g))

def LowerReady (r : Obstruction.Row) (D : Requests.Data) (h g : Nat) : Prop :=
  ∃ L I M, DelayPlan r.b L I M (D.C-1) (Matched.Group r g) ∧ delayCutoff r.b L ≤ h

structure LaunchAt (F : Data r D) (h : Nat) : Prop where
  large : 24 ≤ h
  common : ∃ L I M, DelayPlan r.b L I M D.C (AllPhases r) ∧ delayCutoff r.b L ≤ h
  feed : Feed F
  widths : ∀ j, 1 ≤ j → j < r.J → ∀ g < r.groups,
    1 ≤ F.left j g ∧ F.left j g < r.b ∧
    (Reverse.margin r.b : Int) ≤ D.C + j + ↑(r.b-F.left j g : Nat)
  first : ∀ i < r.groups, WidthChoice r (F.left 1 i) i (LowerReady r D h)

theorem lower_margin (hr : r ∈ Obstruction.rows) (covered : Requests.Covered r D) :
    (Reverse.margin r.b : Int) ≤ D.C - 1 + ↑(r.b-1 : Nat) := by
  have h₀ : 0 < r.groups := (Obstruction.row_groups hr).1
  have base := (Obstruction.row_radix hr).1
  have low := GroupTiming.min_le_floor covered h₀
  have top : GroupTiming.localFloor D 0 ≤ D.C := by
    have inside : 0 < D.floor.length := by rw [covered.shape.2.2.1]; exact h₀
    unfold GroupTiming.localFloor
    rw [List.getElem?_eq_getElem inside]
    exact covered.floors _ (List.getElem_mem inside)
  have big := covered.shape.2.2.2.2.2.2.2.2.1
  unfold Reverse.margin
  omega

theorem lower_ready (hr : r ∈ Obstruction.rows) (covered : Requests.Covered r D)
    (early : Early r.b (D.C-1) (Matched.Group r g)) :
    ∃ H, ∀ h ≥ H, LowerReady r D h g := by
  obtain ⟨N,I,M,plan⟩ := early.delay_plan (Obstruction.row_radix hr).1
    (lower_margin hr covered) (p₀:=8) (fun _ hp => Matched.rotates_group hr hp g)
  exact ⟨delayCutoff r.b N,fun _ large => ⟨N,I,M,plan,large⟩⟩

theorem Launches.first_ready (inputs : Launches F)
    (hr : r ∈ Obstruction.rows) (covered : Requests.Covered r D)
    (hi : i < r.groups) :
    ∃ H, ∀ h ≥ H, WidthChoice r (F.left 1 i) i (LowerReady r D h) := by
  rcases inputs.first i hi with narrow | ⟨two,early⟩ | early
  · exact ⟨0,fun _ _ => .inl narrow⟩
  · obtain ⟨H,low⟩ := lower_ready hr covered early
    exact ⟨H,fun h hh => .inr (.inl ⟨two,low h hh⟩)⟩
  · obtain ⟨H,low⟩ := lower_ready hr covered early
    exact ⟨H,fun h hh => .inr (.inr (low h hh))⟩

theorem Launches.eventual (inputs : Launches F)
    (hr : r ∈ Obstruction.rows) (covered : Requests.Covered r D) :
    ∃ H, ∀ h ≥ H, LaunchAt F h := by
  have hb := (Obstruction.row_radix hr).1
  obtain ⟨N,I,M,plan⟩ := inputs.common.delay_plan hb (high_margin hr covered)
    (p₀:=0) (fun _ _ => all_rotate r _)
  let good := fun i : Fin r.groups => inputs.first_ready hr covered i.isLt
  obtain ⟨H,cap⟩ := fin_bound (fun i => Classical.choose (good i))
  refine ⟨24 + delayCutoff r.b N + H,?_⟩
  intro h hh
  refine ⟨by omega,⟨N,I,M,plan,by omega⟩,inputs.feed,?_,?_⟩
  · intro j hj small g hg
    have floor := inputs.feed j hj small g hg
    have bound := inputs.below j hj small g hg
    have big := maxLeft_spec hr covered small
    unfold beta at floor
    split at floor <;> exact ⟨by omega,by omega,by omega⟩
  intro i hi
  exact Classical.choose_spec (good ⟨i,hi⟩) h (Nat.le_trans (cap ⟨i,hi⟩) (by omega))

/-- Without any lower-coefficient input a single left cell at block
one always works, and full admissible widths remain available above. -/
theorem Launches.of_one (hr : r ∈ Obstruction.rows) (covered : Requests.Covered r D)
    (common : Early r.b D.C (AllPhases r))
    (one : ∀ i < r.groups, F.left 1 i = 1)
    (wide : ∀ j, 2 ≤ j → j < r.J → ∀ i < r.groups, F.left j i = maxLeft r D j) :
    Launches F := by
  refine ⟨common,?_,?_,fun i hi => .inl (Nat.le_of_eq (one i hi))⟩
  · intro j lo top i hi
    by_cases h : j = 1
    · subst j
      simp [beta,one i hi]
    rw [wide j (by omega) top i hi]
    have := (maxLeft_spec hr covered top).1
    unfold beta
    split <;> omega
  intro j lo top i hi
  by_cases h : j = 1
  · subst j
    rw [one i hi]
    have := (maxLeft_spec hr covered top).1
    omega
  exact Nat.le_of_eq (wide j (by omega) top i hi)

end Classification.General.Physical

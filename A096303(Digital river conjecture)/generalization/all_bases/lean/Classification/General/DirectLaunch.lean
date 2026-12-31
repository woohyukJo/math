import Classification.General.DirectRoster

/-!
Instantiate the widths and labels on the 400 rows through base 127.
The comparison hypotheses contain no physical starts, holds, height
placements or solutions of the digital river problem.
-/
namespace Classification.General

namespace Launch

theorem Early.restrict {b : Nat} {a : Int} {allow broad : Int → Prop}
    (src : Early b a broad) (sub : ∀ z, allow z → broad z) : Early b a allow := by
  obtain ⟨I,M,N,wide,early⟩ := src
  refine ⟨I,M,N,wide,?_⟩
  rintro h hh t f le pos start ⟨label,ok,norm⟩
  exact early h hh t f le pos start ⟨label,sub label ok,norm⟩

end Launch

namespace Physical.Post

open FiniteEntrance GroupTiming Launch OrderedCharge.Batch

variable {r : Obstruction.Row} {D : Requests.Data} {i g j e m b α x y : Nat}

/-- A single ordinary width needs an early exit at the group floor.
When the floor is already C, common early exit suffices. -/
structure Comparisons (r : Obstruction.Row) (D : Requests.Data) : Prop where
  common : Early r.b D.C (AllPhases r)
  special : ∀ i < r.groups, needed r i = true → postWidth D (next r i) = 1 →
    localFloor D (next r i) ≠ D.C →
    Early r.b (localFloor D (next r i)) (Matched.Group r (next r i))
  ordinary : ∀ i < r.groups, needed r i = true → postWidth D (next r i) = 1 →
    SplitEnds r (next r i) (localFloor D (next r i)) 1 0
  wide : ∀ i < r.groups, needed r i = true → postWidth D (next r i) = 3 →
    SplitEnds r (next r i) D.C 3 1

/-- Deterministic choices of the physical input data. The speed label
is the dummy b at all sites, even on groups with sharper speed bounds. -/
def left (r : Obstruction.Row) (D : Requests.Data) (j g : Nat) :=
  if j = 1 then
    if lower r D (next r g) then maxLeft r D 1
    else if lower r D g then 2 else 1
  else maxLeft r D j

def data (r : Obstruction.Row) (D : Requests.Data) : Data r D where
  unit := localFloor D
  speed := fun i => D.speed[i]?.getD 0
  left := left r D
  bad j i := r.b ∈ Obstruction.labels r.table j i

theorem row (mem : (r,D) ∈ rows) : r ∈ Obstruction.rows :=
  row_mem (List.mem_filter.mp mem).1

theorem covered (mem : (r,D) ∈ rows) : Requests.Covered r D :=
  Requests.record_covered (List.mem_filter.mp mem).1

theorem Comparisons.at_floor (C : Comparisons r D) (hi : i < r.groups)
    (use : needed r i = true) (w : postWidth D (next r i) = 1) :
    Early r.b (localFloor D (next r i)) (Matched.Group r (next r i)) := by
  by_cases eq : localFloor D (next r i) = D.C
  · rw [eq]
    exact C.common.restrict group_all
  exact C.special i hi use w eq

theorem Comparisons.lower_exit (C : Comparisons r D) (hi : i < r.groups)
    (low : lower r D i = true) :
    Early r.b (D.C-1) (Matched.Group r (next r i)) := by
  simp only [lower,Bool.and_eq_true,beq_iff_eq] at low
  rw [← low.2]
  exact C.at_floor hi low.1.1 low.1.2

theorem Comparisons.launches (C : Comparisons r D) (mem : (r,D) ∈ rows) :
    Launches (data r D) := by
  have hr := row mem
  have ok := covered mem
  refine ⟨C.common,?_,?_,?_⟩
  · intro j lo top g _
    have room := (maxLeft_spec hr ok top).1
    change beta (j+1) ≤ left r D j g
    by_cases eq : j = 1
    · subst j
      rw [left,if_pos rfl,beta,if_pos rfl]
      split
      · omega
      split <;> omega
    rw [left,if_neg eq,beta,if_neg (by omega : j+1 ≠ 2)]
    exact room
  · intro j lo top g _
    have room := (maxLeft_spec hr ok top).1
    change left r D j g ≤ _
    by_cases eq : j = 1
    · subst j
      rw [left,if_pos rfl]
      split <;> try omega
      split <;> omega
    simp [left,eq]
  intro i hi
  change WidthChoice r (left r D 1 i) i _
  rw [left,if_pos rfl]
  split
  · rename_i low
    exact .inr (.inr (C.lower_exit (next_lt hr _) low))
  split
  · rename_i low
    exact .inr (.inl ⟨by decide,C.lower_exit hi low⟩)
  exact .inl (by decide)

theorem Comparisons.marked (C : Comparisons r D) (mem : (r,D) ∈ rows)
    (hi : i < r.groups) (use : needed r i = true) :
    MarkedExit r D (next r i) := by
  rcases width_options mem hi use with w|⟨w,level⟩
  · have top := SiteTiming.cap_le (covered mem) (next_lt (row mem) i)
    rw [SiteTiming.cap,no_cap mem,Option.getD_none] at top
    refine ⟨localFloor D (next r i),Int.le_refl _,top,C.at_floor hi use w,?_⟩
    rw [w,Int.sub_self,Int.toNat_zero]
    exact C.ordinary i hi use w
  refine ⟨D.C,by omega,Int.le_refl _,C.common.restrict group_all,?_⟩
  rw [w,show (D.C-localFloor D (next r i)).toNat = 1 by omega]
  exact C.wide i hi use w

/-- The spare margin covers the full left width for every block
after two. At block two use precisely the checked successor choice. -/
theorem enough_left (mem : (r,D) ∈ rows) (lo : 2 ≤ j) (top : j ≤ r.J)
    (hi : i < r.groups) (absent : r.b ∉ Obstruction.labels r.table j i) :
    (D.C+j-localFloor D (next r i)).toNat ≤ left r D (j-1) (next r i) := by
  have hr := row mem
  obtain ⟨count,high⟩ := post_room hr (covered mem) (next_lt hr i) top
  have full : (D.C+j-localFloor D (next r i)).toNat ≤ maxLeft r D (j-1) := by
    unfold maxLeft
    omega
  by_cases eq : j = 2
  · subst j
    have del : second r i = true := by simp [second,absent]
    rw [show (2:Nat)-1=1 by decide] at full ⊢
    rw [left,if_pos rfl]
    rcases short_or_lower mem hi del with long|⟨low,price⟩
    · rw [if_pos long]
      exact full
    rw [if_pos low]
    split <;> omega
  rw [left,if_neg (by omega : j-1 ≠ 1)]
  exact full

theorem Comparisons.outputs (C : Comparisons r D) (mem : (r,D) ∈ rows) :
    OutputTests (data r D) := by
  intro j lo top i hi ok
  have absent : r.b ∉ Obstruction.labels r.table j i := ok
  refine ⟨C.marked mem hi (needed_of_absent lo top absent),enough_left mem lo top hi absent,?_⟩
  simp [SiteTiming.launch,SiteTiming.width,SiteTiming.later,no_cap mem,postWidth]

end Physical.Post
end Classification.General

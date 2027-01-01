import Classification.General.PreBackward
import Classification.General.PreZeroLaunch
import Classification.General.PreInvCover

/-!
Between the certified lower price and the high-coefficient barrier,
a failed comparison has its actual first speed line. A launch at each
preceding phase on either of two uniform lists is enough for the
inverse test. No bound on the first order of a stabilized list is used.
-/
namespace Classification.General.Physical.Pre

open OrderedCharge.Batch PreTail Matched LinePortion GroupTiming

variable {r : Obstruction.Row} {D : Requests.Data} {i e m : Nat}

def sizeTest (r : Obstruction.Row) (D : Requests.Data) :=
  decide (D.speedMin ≤ (↑(low r+3 : Nat) : Int) ∧
    5*((↑(low r+3 : Nat) : Int)-D.floorMin) ≤ 3*r.b)

set_option maxRecDepth 9000 in
theorem sizes : WideWitness.broad.all (fun u => sizeTest u.1 u.2) = true := by decide +kernel

theorem speed_ceiling (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b)
    (hi : i < r.groups) :
    fastAt r D i ≤ low r+3 ∧ 5*((fastAt r D i:Int)-D.floorMin) ≤ 3*r.b := by
  have row : (r,D) ∈ WideWitness.broad := List.mem_filter.mpr ⟨mem,decide_eq_true hb⟩
  have test := List.all_eq_true.mp sizes _ row
  unfold sizeTest at test
  obtain ⟨left,right⟩ := of_decide_eq_true test
  dsimp only at left right
  have limit : baseSpeed D i ≤ (↑(low r+3 : Nat) : Int) := by
    unfold baseSpeed
    rw [local_speed mem hb hi]
    exact left
  unfold fastAt
  have upper := (cutPrice_spec (fun c => Realizes r.b c 1 (Group r i))
    (baseSpeed D i) (↑(low r+3 : Nat) : Int)).2.1
  rw [Int.max_eq_right limit] at upper
  omega

def High (r : Obstruction.Row) :=
  ∀ i < r.groups, Fast r.b (low r+3) (Group r i)

def First (r : Obstruction.Row) (i a : Nat) : Prop :=
  Realizes r.b a 1 (Group r i) ∧ ∀ c, Realizes r.b c 1 (Group r i) → (a : Int) ≤ c

theorem first_of_failure (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b)
    (speed : Speeds r D) (high : High r) (hi : i < r.groups) (fail : ¬Pass r D i) :
    fastAt r D i ≤ low r+2 ∧ First r i (fastAt r D i) := by
  have edge := (speed_ceiling mem hb hi).1
  have ne : fastAt r D i ≠ low r+3 := by
    intro eq
    apply fail
    rw [Pass,eq]
    exact high i hi
  have price := fast_spec speed hi
  exact ⟨by omega,price.2.2.resolve_left (by omega),price.2.1⟩

def LastList (r : Obstruction.Row) (i a : Nat) :=
  ∀ p, prev r i p → Frequent r a p

/-- The remaining fast-passage statements involve actual first lines,
and only groups on which the passage test fails. -/
structure Windows (r : Obstruction.Row) (D : Requests.Data) : Prop where
  last : ∀ i < r.groups, ¬ Pass r D i → First r i (fastAt r D i) →
    LastList r i (fastAt r D i) ∨ LastList r i (fastAt r D i+1)
  adjacent : ∀ i < r.groups, ¬ Pass r D i → ¬ Pass r D (Obstruction.nextGroup r.table i) →
    First r i (fastAt r D i) →
    First r (Obstruction.nextGroup r.table i) (fastAt r D (Obstruction.nextGroup r.table i)) →
    fastAt r D i ≤ fastAt r D (Obstruction.nextGroup r.table i)+1

theorem Windows.reject (W : Windows r D) (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b)
    (speed : Speeds r D) (high : High r) : Obstructions r D := by
  have hr := (List.of_mem_zip mem).1
  constructor
  · intro i hi fail
    obtain ⟨ceiling,first⟩ := first_of_failure mem hb speed high hi fail
    have lowPrice := (fast_spec speed hi).1
    have := local_speed mem hb hi
    have := (room mem hb).1
    apply Backward.candidate mem hb speed hi
    refine ⟨ceiling,?_⟩
    rcases W.last i hi fail first with list|list
    · exact .inl (supported_of_launches hr (by omega) list)
    exact .inr (supported_of_launches hr (by omega) list)
  intro i hi first next
  have hj : Obstruction.nextGroup r.table i < r.groups :=
    Nat.mod_lt _ (Obstruction.row_groups hr).1
  exact W.adjacent i hi first next (first_of_failure mem hb speed high hi first).2
    (first_of_failure mem hb speed high hj next).2

theorem Windows.remaining (W : Windows r D) (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b)
    (speed : Speeds r D) (peaks : PeakBatch.Peaks r D) (high : High r)
    (inverses : PreInv.checked = true) (placed : PlacementTests (fixed r D) e m) :
    Remaining r D e m :=
  (W.reject mem hb speed high).remaining mem peaks speed
    (fun _ hi _ cand => listed inverses mem hb hi cand) placed

end Classification.General.Physical.Pre

import Classification.General.WideLaunch
import Classification.General.OrderedRoster
import Classification.General.PeakBatch

/-! Input choices in the pre-hold branch. Block two always uses
the dummy label. Only a possible failure at later blocks needs an
actual speed label or a transition to the following group. -/
namespace Classification.General.Physical.Pre

open GroupTiming SiteTiming LinePortion Matched OrderedCharge.Batch

variable {r : Obstruction.Row} {D : Requests.Data} {i j k g : Nat}
  {unit : Nat → Int} {tag : Nat → Option Nat}

def rowCheck (r : Obstruction.Row) :=
  (List.range r.groups).all fun i =>
    decide (r.b ∈ Obstruction.entries r.table.second i) &&
      (Obstruction.entries r.table.later i).all (fun k => decide (k ≤ r.b+1))

set_option maxRecDepth 8000 in
theorem audited : WideWitness.broad.all (fun r => rowCheck r.1) = true := by decide +kernel

theorem labels (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b) (hi : i < r.groups) :
    r.b ∈ Obstruction.entries r.table.second i ∧
    ∀ k ∈ Obstruction.entries r.table.later i, k ≤ r.b+1 := by
  have broad : (r,D) ∈ WideWitness.broad := List.mem_filter.mpr ⟨mem,decide_eq_true hb⟩
  have h := List.all_eq_true.mp (List.all_eq_true.mp audited _ broad) i (List.mem_range.mpr hi)
  simpa only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] using h

theorem has_cap (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b) :
    D.cap.isSome = true := by
  cases eq : D.cap with
  | some => rfl
  | none =>
    have := ((Requests.record_covered mem).direct eq).1
    omega

def active (tag : Nat → Option Nat) (j i : Nat) := j = 2 ∨ (tag i).isSome = true

def price (D : Requests.Data) (tag : Nat → Option Nat) (i : Nat) :=
  (tag i).getD (D.speed[i]?.getD 0)

def choice (r : Obstruction.Row) (D : Requests.Data) (unit : Nat → Int)
    (tag : Nat → Option Nat) : Data r D :=
  data r D unit (price D tag) (active tag)

/-- The unit input is a lower bound on every realized unit line,
capped by the value used to generate the timing requests. -/
structure UnitPrices (r : Obstruction.Row) (D : Requests.Data) (unit : Nat → Int) : Prop where
  range : ∀ i < r.groups, localFloor D i ≤ unit i ∧ unit i ≤ SiteTiming.cap D i
  valid : ∀ i < r.groups, ∀ c, Realizes r.b c 0 (Group r i) → unit i ≤ c

structure Failures (r : Obstruction.Row) (tag : Nat → Option Nat) : Prop where
  valid : ∀ i < r.groups, ∀ k, tag i = some k →
    ∀ c, Realizes r.b c 1 (Group r i) → (k:Int) ≤ c
  listed : ∀ i < r.groups, ∀ k, tag i = some k → k ∈ Obstruction.entries r.table.later i
  next : ∀ i < r.groups, ∀ k l, tag i = some k →
    tag (Obstruction.nextGroup r.table i) = some l → k ≤ l+1

theorem dummy (r : Obstruction.Row) (D : Requests.Data) (unit : Nat → Int)
    (tag : Nat → Option Nat) (i : Nat) : (choice r D unit tag).label 2 i = r.b := by
  simp [Data.label,later]

theorem present (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b) (hj : 3 ≤ j)
    (hit : (choice r D unit tag).bad j i) :
    tag i = some ((choice r D unit tag).label j i) := by
  have marked : (tag i).isSome = true := (show active tag j i from hit).resolve_left (by omega)
  obtain ⟨k,found⟩ := Option.isSome_iff_exists.mp marked
  simp [Data.label,later,has_cap mem hb,hj,choice,data,price,found]

theorem prepared (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b)
    (peaks : PeakBatch.Peaks r D) (speeds : Speeds r D)
    (U : UnitPrices r D unit) (F : Failures r tag) :
    Prices (choice r D unit tag) := by
  refine ⟨⟨peaks,U.range,U.valid,speeds⟩,?_,?_,?_⟩
  · intro i hi c line
    change (↑(price D tag i):Int) ≤ c
    unfold price
    cases eq : tag i with
    | none => exact speeds i hi c line
    | some k => exact F.valid i hi k eq c line
  · intro j i hj _ hi bad
    by_cases two : j=2
    · subst j
      rw [dummy]
      exact (labels mem hb hi).1
    rw [Obstruction.labels,if_neg two]
    exact F.listed i hi _ (present mem hb (by omega) bad)
  intro j i g hj _ hi hg bad bad' follow
  have first := present mem hb (by omega : 3 ≤ j+1) bad'
  by_cases two : j=2
  · subst j
    rw [dummy]
    exact (labels mem hb hg).2 _ (F.listed _ hg _ first)
  have second := present mem hb (by omega : 3 ≤ j) bad
  exact F.next g hg _ _ first (by rwa [follow])

end Classification.General.Physical.Pre

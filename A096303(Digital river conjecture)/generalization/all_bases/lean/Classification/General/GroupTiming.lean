import Classification.General.BernoulliLines
import Classification.General.HighLine

/-!
The price condition is used at a later site only *after* the observed
speed coefficient survives the combinatorial pruning. It need not hold
unconditionally at every hypothetical site on a row.
-/
namespace Classification.General

open Mass LinePortion Matched

namespace GroupTiming

variable {r : Obstruction.Row} {D : Requests.Data} {i j : Nat}
  {unit : Nat → Int} {c v : Int}

def localFloor (D : Requests.Data) (i : Nat) := D.floor[i]?.getD 0
def baseSpeed (D : Requests.Data) (i : Nat) : Int := (D.speed[i]?.getD 0 : Nat)

theorem min_le_floor (covered : Requests.Covered r D) (hi : i < r.groups) :
    D.floorMin ≤ localFloor D i := by
  have ok : i < D.floor.length := by rw [covered.shape.2.2.1]; exact hi
  unfold localFloor Requests.Data.floorMin
  rw [List.getElem?_eq_getElem ok]
  cases h : D.floor.min? with
  | none =>
    have := List.min?_eq_none_iff.mp h
    rw [this] at ok
    exact False.elim (Nat.not_lt_zero _ ok)
  | some x =>
    have prop := (List.min?_eq_some_iff (fun n : Int => Int.le_refl n)
      (fun a b => by rw [Int.min_def]; split <;> simp)
      (fun _ _ _ => Int.le_min) (fun _ _ _ _ => Int.le_antisymm)).mp h
    exact prop.2 _ (List.getElem_mem ok)

theorem pre_le_floor (covered : Requests.Covered r D) (hi : i < r.groups) :
    SiteTiming.floor D j i ≤ localFloor D i := by
  unfold SiteTiming.floor
  split
  · exact min_le_floor covered hi
  · exact Int.le_refl _

/-- The independent comparison inputs for one row. Only one peak
coefficient is used in each group. -/
structure Bounds (r : Obstruction.Row) (D : Requests.Data) (unit : Nat → Int) : Prop where
  peak : ∀ i < r.groups, ∃ K, PeakAt r.b (localFloor D i-1) K (Group r i)
  range : ∀ i < r.groups, localFloor D i ≤ unit i ∧ unit i ≤ SiteTiming.cap D i
  slope_one : ∀ i < r.groups, ∀ a, Realizes r.b a 0 (Group r i) → unit i ≤ a
  slope_b : ∀ i < r.groups, ∀ a, Realizes r.b a 1 (Group r i) → baseSpeed D i ≤ a

theorem Bounds.linear (B : Bounds r D unit) (hr : r ∈ Obstruction.rows)
    (hi : i < r.groups) :
    ∃ K, LinearPeak r.b (localFloor D i) K (Group r i) := by
  obtain ⟨K,h⟩ := B.peak i hi
  exact ⟨K,linear_of_top hr h⟩

theorem Bounds.cost (B : Bounds r D unit) (hr : r ∈ Obstruction.rows)
    (hi : i < r.groups) (line : Realizes r.b c v (Group r i)) :
    localFloor D i ≤ c := by
  obtain ⟨_,peak⟩ := B.linear hr hi
  have := (Obstruction.row_radix hr).1
  exact line.coefficient_lower (by omega) peak

theorem Bounds.early_peak (B : Bounds r D unit) (hr : r ∈ Obstruction.rows)
    (covered : Requests.Covered r D) (hi : i < r.groups) :
    ∃ K, PeakAt r.b (EarlyTiming.floor D i-1) K (Group r i) := by
  obtain ⟨K,peak⟩ := B.linear hr hi
  have le : EarlyTiming.floor D i ≤ localFloor D i := by
    unfold EarlyTiming.floor
    split
    · exact min_le_floor covered hi
    · exact Int.le_refl _
  exact ⟨K,fun order seg ok phase => peak (by omega) order seg ok phase⟩

theorem Bounds.early (B : Bounds r D unit) (hr : r ∈ Obstruction.rows)
    (covered : Requests.Covered r D) (hi : i < r.groups) : EarlyTiming.ForGroup r D i := by
  have hb := (Obstruction.row_radix hr).1
  have req := Requests.Required.early hr (by decide : 0 < 2) hi
  have gap : ((EarlyTiming.request r D i).p : Int) = baseSpeed D i-SiteTiming.cap D i := by
    simpa [EarlyTiming.request,Requests.normalized,baseSpeed,SiteTiming.cap] using
      (covered.timing 0 i req).1.2.1
  have order := (EarlyTiming.parameters hr covered hi).1.upper
  change EarlyTiming.floor D i ≤ SiteTiming.cap D i at order
  obtain ⟨K,peak⟩ := B.early_peak hr covered hi
  apply SelectedBounds.early
  refine selected_of_lines (show 3 ≤ r.b by omega)
    (fun _ h => rotates_group hr h i) ?_
  intro c v line
  have low : LinearPeak r.b (EarlyTiming.floor D i) K (Group r i) := linear_of_top hr peak
  exact line.permitted_of_peak hb low
    (fun _ => line.coefficient_lower (show 2 ≤ r.b by omega) low) (fun eq => by
      have := B.slope_b i hi c (eq ▸ line)
      omega)

/-- A surviving label raises the speed lower bound only on the
later part of the pre-hold branch. The dummy value is never used as a
speed estimate on the other branch or in block two. -/
def Eligible (r : Obstruction.Row) (D : Requests.Data) (j i : Nat) : Prop :=
  SiteTiming.later D j = true →
    ∀ a, Realizes r.b a 1 (Group r i) → (Requests.labelMin r j i : Int) ≤ a

theorem eligible_of_label {s : Nat} (mem : s ∈ Requests.live r j i)
    (true_label : SiteTiming.later D j = true →
      ∀ a, Realizes r.b a 1 (Group r i) → (s : Int) ≤ a) : Eligible r D j i :=
  fun later a line => Int.le_trans (Int.ofNat_le.mpr (Requests.labelMin_le mem))
    (true_label later a line)

theorem Bounds.speed (B : Bounds r D unit) (hi : i < r.groups) (use : Eligible r D j i)
    (line : Realizes r.b c 1 (Group r i)) : SiteTiming.speed r D j i ≤ c := by
  have first := B.slope_b _ hi _ line
  unfold SiteTiming.speed
  simp only [baseSpeed] at first
  split
  · rename_i later
    rw [Int.max_def]
    have := use later c line
    split <;> omega
  · exact first

theorem Bounds.inputs (B : Bounds r D unit) (hr : r ∈ Obstruction.rows)
    (covered : Requests.Covered r D) (req : Requests.Required r j i) (hj : 1 ≤ j)
    (gate : Eligible r D j i) : SiteTiming.Inputs r D j i (unit i) := by
  have hi : i < r.groups := req.2.1
  have hb := (Obstruction.row_radix hr).1
  have range := B.range i hi
  have floor := pre_le_floor (j:=j) covered hi
  obtain ⟨K,peak⟩ := B.linear hr hi
  have low : LinearPeak r.b (SiteTiming.floor D j i) K (Group r i) :=
    fun ha order seg ok phase => peak (by omega) order seg ok phase
  have gap := (SiteTiming.coordinates covered req hj).2.2.2.1
  refine ⟨Int.le_trans floor range.1,range.2,SelectedBounds.site ?_⟩
  refine selected_of_lines (show 3 ≤ r.b by omega)
    (fun _ h => rotates_group hr h i) ?_
  intro c v line
  apply line.permitted_of_peak hb low
  · exact fun eq => B.slope_one _ hi c (eq ▸ line)
  intro eq
  have := B.speed hi gate (c:=c) (eq ▸ line)
  omega

theorem Bounds.capture (B : Bounds r D unit) (hr : r ∈ Obstruction.rows)
    (covered : Requests.Covered r D) :
    ∃ n T W : Nat, ∀ h ≥ n, ∀ {e d0 Y x k : Nat},
      BridgeBoundary r.b e d0 h Y D.C →
      (2^k*r.x+(x+e)) % (r.b-1) = 0 → FiniteEntrance.FreshMark r.b e h Y x D.C →
      EarlyHit r.b e (r.b^h) Y T W x :=
  EarlyTiming.capture hr covered (fun _ hi => B.early hr covered hi)
    (fun _ hi => B.early_peak hr covered hi)

def ActiveDelays (r : Obstruction.Row) (D : Requests.Data) (unit : Nat → Int)
    (h : Nat) : Prop :=
  ∀ j i, 1 ≤ j → Requests.Required r j i → Eligible r D j i →
    SiteTiming.AtSite r D j i (unit i) h (h^3+1)

/-- The common cutoff is independent of the actual speed coefficients.
In particular no lower bound inferred from a hypothetical obstruction
is imposed on a group that does not realize it. -/
theorem Bounds.delays (B : Bounds r D unit) (hr : r ∈ Obstruction.rows)
    (covered : Requests.Covered r D) :
    Mass.Slack.Eventually (ActiveDelays r D unit) := by
  let test := fun (p : Nat × Nat) h => 1 ≤ p.1 → Eligible r D p.1 p.2 →
    SiteTiming.AtSite r D p.1 p.2 (unit p.2) h (h^3+1)
  have one : ∀ p ∈ Requests.sites r, Mass.Slack.Eventually (test p) := by
    rintro ⟨j,i⟩ mem
    have req := (Requests.sites_iff hr).mp mem
    by_cases yes : 1 ≤ j ∧ Eligible r D j i
    · obtain ⟨M,_,late⟩ := (B.inputs hr covered req yes.1 yes.2).delay covered req yes.1
      have := (Obstruction.row_radix hr).1
      obtain ⟨n,tiny⟩ := SiteTiming.cubic_small (by omega : 2 ≤ r.b) M
      exact ⟨M+8+n,fun h hh _ _ => late h (by omega) _ (tiny h (by omega))⟩
    exact ⟨0,fun _ _ hj ok => False.elim (yes ⟨hj,ok⟩)⟩
  exact (Requests.eventually_all _ one).imp fun _ h j i hj req gate =>
    h (j,i) ((Requests.sites_iff hr).mpr req) hj gate

theorem ActiveDelays.initial {h : Nat} (delays : ActiveDelays r D unit h)
    (hr : r ∈ Obstruction.rows) (hi : i < r.groups) :
    SiteTiming.AtSite r D 1 i (unit i) h (h^3+1) :=
  delays 1 i (by decide) (Requests.Required.early hr (by decide) hi)
    (fun later => by simp [SiteTiming.later] at later)

end GroupTiming
end Classification.General

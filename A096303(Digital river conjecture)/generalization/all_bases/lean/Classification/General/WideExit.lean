import Classification.General.WideRoster
import Classification.General.WideDelay

/-!
Apply the same predecessor argument at both widths. At width three
the upper branch even holds without the extra one-cell slack.
-/
namespace Classification.General.Physical.Post

open FiniteEntrance GroupTiming Launch OrderedCharge.Batch Matched

variable {r : Obstruction.Row} {D : Requests.Data} {i b α m e x y : Nat}

theorem wide_split (S : Starts r D) (unit : WideUnits r D) (mem : (r,D) ∈ rows)
    (peaks : PeakBatch.Peaks r D) (speed : Speeds r D)
    (hi : i < r.groups) (use : needed r i = true) (width : postWidth D (next r i) = 3)
    (l : Nat) : SplitEnds r (next r i) D.C 3 l := by
  have hr := row mem
  have hg := next_lt hr i
  have hb := (Obstruction.row_radix hr).1
  have floor := (wide_facts mem hi use width).2.2.2
  obtain ⟨low,cap,high⟩ := floor_bounds mem hg
  obtain ⟨K,H,ctrl⟩ := controls mem peaks speed hg low (Int.le_refl _)
  have peak : LinearPeak r.b (localFloor D (next r i)) K (Group r (next r i)) :=
    (ctrl H (Nat.le_refl _)).peak
  rw [floor] at peak
  obtain ⟨U,delayed⟩ := WidePrice.delayed (by omega : 3 ≤ r.b)
    (fun _ hk => rotates_group hr hk _) peak (by omega)
    (unit.cuts mem peaks speed hi use width)
  have pace : CutGap.Pace r.b D.C (Group r (next r i)) U 0 2 := by
    intro p k F lo hi x wait order stop init seg ok tag
    exact Nat.le_trans (Nat.le_of_lt (delayed wait order stop init seg ok tag))
      (Nat.le_add_right _ _)
  exact CutGap.split_pace hr ctrl (S.common.restrict group_all) (by omega)
    (Nat.le_refl _) pace l

theorem WideUnits.ends (unit : WideUnits r D) (S : Starts r D) (mem : (r,D) ∈ rows)
    (peaks : PeakBatch.Peaks r D) (speed : Speeds r D) : WideEnds r D :=
  fun _ hi use w => wide_split S unit mem peaks speed hi use w 1

theorem meet_of_units (hb : 11 ≤ b) (upper : b ≤ 127)
    (factor : b-1=2^α*m) (odd : m%2=1) (S : ForBase b Starts)
    (unit : ForBase b WideUnits) (peaks : ForBase b PeakBatch.Peaks)
    (speed : ForBase b Speeds) (hx : Permitted e x) (hy : Permitted e y) :
    Meet b e x y ↔ ∃ n, (x+e)%m = 2^n*(y+e)%m := by
  apply meet_of_starts hb upper factor odd S _ peaks speed hx hy
  intro r D mem eq
  exact (unit r D mem eq).ends (S r D mem eq) mem (peaks r D mem eq) (speed r D mem eq)

/-- Below the first marked base the line hypothesis is empty. -/
theorem no_wide (upper : b < 43) : ForBase b WideUnits := by
  intro r D mem eq i hi use width
  have := (wide_facts mem hi use width).1
  omega

end Classification.General.Physical.Post

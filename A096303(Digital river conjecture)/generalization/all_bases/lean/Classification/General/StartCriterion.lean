import Classification.General.OrdinaryExit

/-!
For the post-hold branch, width one is now automatic from the
already required comparisons. The only endpoint input left in this
reduction is on the 29 marked groups of width three.
-/
namespace Classification.General.Physical.Post

open FiniteEntrance GroupTiming Launch OrderedCharge.Batch

variable {r : Obstruction.Row} {D : Requests.Data} {i g b α m e x y : Nat}

structure Starts (r : Obstruction.Row) (D : Requests.Data) : Prop where
  common : Early r.b D.C (AllPhases r)
  special : ∀ i < r.groups, needed r i = true → postWidth D (next r i) = 1 →
    localFloor D (next r i) ≠ D.C →
    Early r.b (localFloor D (next r i)) (Matched.Group r (next r i))

def WideEnds (r : Obstruction.Row) (D : Requests.Data) : Prop :=
  ∀ i < r.groups, needed r i = true → postWidth D (next r i) = 3 →
    SplitEnds r (next r i) D.C 3 1

theorem Starts.at_floor (S : Starts r D) (hi : i < r.groups)
    (use : needed r i = true) (w : postWidth D (next r i) = 1) :
    Early r.b (localFloor D (next r i)) (Matched.Group r (next r i)) := by
  by_cases eq : localFloor D (next r i) = D.C
  · rw [eq]; exact S.common.restrict group_all
  exact S.special i hi use w eq

theorem floor_bounds (mem : (r,D) ∈ rows) (hg : g < r.groups) :
    localFloor D g ≤ D.C ∧ localFloor D g ≤ ↑(r.b-1 : Nat) ∧
      (Reverse.margin r.b : Int) ≤ localFloor D g + ↑(r.b-1 : Nat) := by
  have hr := row mem
  have ok := covered mem
  have up := SiteTiming.cap_le ok hg
  rw [SiteTiming.cap,no_cap mem,Option.getD_none] at up
  have top : localFloor D g ≤ D.C := up
  have high := (post_room hr ok hg (Nat.zero_le _)).2
  have room := ok.shape.2.2.2.2.2.2.1
  have base := (Obstruction.row_radix hr).1
  exact ⟨top,by omega,by omega⟩

theorem Starts.comparisons (S : Starts r D) (mem : (r,D) ∈ rows)
    (peaks : PeakBatch.Peaks r D) (speed : Speeds r D) (wide : WideEnds r D) :
    Comparisons r D := by
  refine ⟨S.common,S.special,?_,wide⟩
  intro i hi use w
  have hr := row mem
  have hg := next_lt hr i
  obtain ⟨hiC,top,high⟩ := floor_bounds mem hg
  obtain ⟨K,H,ctrl⟩ := controls mem peaks speed hg (Int.le_refl _) hiC
  exact CutGap.split_ordinary hr ctrl (S.at_floor hi use w) high top

theorem Starts.success (S : Starts r D) (mem : (r,D) ∈ rows)
    (peaks : PeakBatch.Peaks r D) (speed : Speeds r D) (wide : WideEnds r D)
    (factor : r.b-1=2^α*m) (odd : m%2=1) (e : Nat) : RowSuccess r e :=
  (S.comparisons mem peaks speed wide).success mem peaks speed factor odd e

theorem meet_of_starts (hb : 11 ≤ b) (upper : b ≤ 127)
    (factor : b-1=2^α*m) (odd : m%2=1) (early : ForBase b Starts)
    (wide : ForBase b WideEnds) (peaks : ForBase b PeakBatch.Peaks)
    (speed : ForBase b Speeds) (hx : Permitted e x) (hy : Permitted e y) :
    Meet b e x y ↔ ∃ n, (x+e)%m = 2^n*(y+e)%m := by
  apply meet_iff hb upper factor odd _ peaks speed hx hy
  intro r D mem eq
  exact (early r D mem eq).comparisons mem (peaks r D mem eq)
    (speed r D mem eq) (wide r D mem eq)

end Classification.General.Physical.Post

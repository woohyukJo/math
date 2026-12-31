import Classification.General.DirectLaunch

/-!
For bases 11 through 127 the post-hold criterion no longer takes
physical path assumptions. All phase and width choices are read from
the checked records. The comparison premises are independent of the
drift and the starting values.
-/

namespace Classification.General.Physical.Post

open GroupTiming OrderedCharge.Batch FiniteEntrance

variable {r : Obstruction.Row} {D : Requests.Data} {b e m α x y : Nat}

theorem bounds (mem : (r,D) ∈ rows) (peaks : PeakBatch.Peaks r D)
    (speed : Speeds r D) : Bounds r D (localFloor D) := by
  have hr := row mem
  refine ⟨peaks,?_,?_,speed⟩
  · intro i _
    simp [SiteTiming.cap,no_cap mem,localFloor]
  intro i hi c line
  obtain ⟨K,peak⟩ := peaks i hi
  have := (Obstruction.row_radix hr).1
  exact line.coefficient_lower (by omega) (Matched.linear_of_top hr peak)

theorem label (mem : (r,D) ∈ rows) (j i : Nat) :
    (data r D).label j i = r.b := by
  simp [Data.label,SiteTiming.later,no_cap mem]

theorem prices (mem : (r,D) ∈ rows) (peaks : PeakBatch.Peaks r D)
    (speed : Speeds r D) : Prices (data r D) := by
  refine ⟨bounds mem peaks speed,speed,?_,?_⟩
  · intro j i _ _ _ bad
    rw [label mem]
    exact bad
  intro j i g _ _ _ _ _ _ _
  rw [label mem,label mem]
  exact Nat.le_succ _

theorem Comparisons.success (C : Comparisons r D) (mem : (r,D) ∈ rows)
    (peaks : PeakBatch.Peaks r D) (speed : Speeds r D)
    (factor : r.b-1 = 2^α*m) (odd : m%2=1) (e : Nat) : RowSuccess r e :=
  ((C.outputs mem).placements (row mem) (covered mem) e m).success (row mem)
    (covered mem) (prices mem peaks speed) (C.launches mem) factor odd

def ForBase (b : Nat) (goal : Obstruction.Row → Requests.Data → Prop) : Prop :=
  ∀ r D, (r,D) ∈ rows → r.b = b → goal r D

theorem reduction (upper : b ≤ 127) (C : ForBase b Comparisons)
    (peaks : ForBase b PeakBatch.Peaks) (speed : ForBase b Speeds) (e m : Nat) :
    ReducedInputs b m e := by
  intro r hr eq
  obtain ⟨D,hd,cov⟩ := Requests.row_covered hr
  have base := cov.shape.1
  have key := cov.shape.2.1
  have mem : (r,D) ∈ rows := List.mem_filter.mpr
    ⟨identified hr hd base key,decide_eq_true (by change r.b ≤ 127; omega)⟩
  have comp := C r D mem eq
  exact ⟨D,hd,base,key,data r D,prices mem (peaks r D mem eq) (speed r D mem eq),
    comp.launches mem,(comp.outputs mem).placements hr cov e m⟩

theorem meet_iff (hb : 11 ≤ b) (upper : b ≤ 127)
    (factor : b-1=2^α*m) (odd : m%2=1)
    (C : ForBase b Comparisons) (peaks : ForBase b PeakBatch.Peaks)
    (speed : ForBase b Speeds) (hx : Permitted e x) (hy : Permitted e y) :
    Meet b e x y ↔ ∃ n, (x+e)%m = 2^n*(y+e)%m :=
  (reduction upper C peaks speed e m).meet_iff hb (by omega) factor odd hx hy

end Classification.General.Physical.Post

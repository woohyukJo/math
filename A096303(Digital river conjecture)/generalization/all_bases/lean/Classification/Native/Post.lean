import Classification.General.StartCriterion
import Classification.Native.PeakData
import Classification.Native.OrderedData

/-!
Discharge exactly those numerical assumptions that have already been
checked. The conditional theorem for a single base only asks for
remaining speed rows of that base. The aggregate for 67 through 127
uses no extra speed rows. Neither result assumes a physical entrance.
-/
namespace Classification.Native.Post

open General General.Physical.Post General.OrderedCharge.Batch

variable {b e m α x y : Nat}

def Remaining (b : Nat) : Prop :=
  ∀ r D, (r,D) ∈ remaining → r.b = b → Speeds r D

theorem remaining_of_large (hb : 67 ≤ b) : Remaining b := by
  intro r D mem eq
  have bad := other_iff.mp (List.mem_filter.mp mem).2
  exact (not_missing (by omega : 67 ≤ r.b) bad).elim

theorem peaks (b : Nat) : ForBase b PeakBatch.Peaks :=
  fun _ _ mem _ => Peak.all_peaks (List.mem_filter.mp mem).1

theorem speeds (rest : Remaining b) : ForBase b Speeds := by
  intro r D mem eq
  have listed := (List.mem_filter.mp mem).1
  by_cases absent : (r.b,r.x) ∈ missing
  · exact rest r D (List.mem_filter.mpr ⟨listed,other_iff.mpr absent⟩) eq
  exact Classification.Native.OrderedCharge.covered listed absent

theorem meet_iff (hb : 11 ≤ b) (upper : b ≤ 127)
    (factor : b-1=2^α*m) (odd : m%2=1)
    (C : ForBase b Comparisons) (rest : Remaining b)
    (hx : Permitted e x) (hy : Permitted e y) :
    Meet b e x y ↔ ∃ n, (x+e)%m = 2^n*(y+e)%m :=
  General.Physical.Post.meet_iff hb upper factor odd C (peaks b) (speeds rest) hx hy

theorem meet_iff_from67 (hb : 67 ≤ b) (upper : b ≤ 127)
    (factor : b-1=2^α*m) (odd : m%2=1) (C : ForBase b Comparisons)
    (hx : Permitted e x) (hy : Permitted e y) :
    Meet b e x y ↔ ∃ n, (x+e)%m = 2^n*(y+e)%m :=
  meet_iff (by omega) upper factor odd C (remaining_of_large hb) hx hy

/-- The 1,094 width-one alternatives are supplied by the kernel.
The remaining endpoint hypotheses concern the 29 width-three groups. -/
theorem meet_of_starts (hb : 11 ≤ b) (upper : b ≤ 127)
    (factor : b-1=2^α*m) (odd : m%2=1) (S : ForBase b Starts)
    (wide : ForBase b WideEnds) (rest : Remaining b)
    (hx : Permitted e x) (hy : Permitted e y) :
    Meet b e x y ↔ ∃ n, (x+e)%m = 2^n*(y+e)%m :=
  General.Physical.Post.meet_of_starts hb upper factor odd S wide (peaks b) (speeds rest) hx hy

theorem meet_of_starts_from67 (hb : 67 ≤ b) (upper : b ≤ 127)
    (factor : b-1=2^α*m) (odd : m%2=1) (S : ForBase b Starts)
    (wide : ForBase b WideEnds) (hx : Permitted e x) (hy : Permitted e y) :
    Meet b e x y ↔ ∃ n, (x+e)%m = 2^n*(y+e)%m :=
  meet_of_starts (by omega) upper factor odd S wide (remaining_of_large hb) hx hy

end Classification.Native.Post

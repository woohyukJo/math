import Ternary.Blocks
import Ternary.Last
import Ternary.Induction
import Ternary.Rows
import Ternary.Early
import Ternary.Guard

namespace Ternary

theorem ofWindows (prep : Preparation) (arr : ∀ r, Arrival (scale (r+1))) :
    Statement := conditional base prep arr

theorem ofStages (st : Intervals)
    (active : ∀ r, ThroughActive (scale (r+1)))
    : Statement := by
  apply ofWindows (prepare (intervals st))
  intro r
  have := scaleLower (r+1)
  exact arrive (by omega) (active r) (lastBounds r)

theorem ofActive (active : ∀ r, ThroughActive (scale (r+1))) : Statement := by
  apply ofWindows preparation
  intro r
  have := scaleLower (r+1)
  exact arrive (by omega) (active r) (lastBounds r)

/-- Every positive ternary digital river meets the river of 1. -/
theorem statement : Statement := ofActive through

/-- Pairwise meeting, with independent iteration counts. -/
theorem pairwise (x y : Nat) (hx : 1 ≤ x) (hy : 1 ≤ y) : Meet x y := by
  obtain ⟨a,b,h⟩ := statement x hx
  obtain ⟨c,d,g⟩ := statement y hy
  refine ⟨a+d,c+b,?_⟩
  rw [iter_add,iter_add F c,h,g,← iter_add,← iter_add,Nat.add_comm b d]

end Ternary

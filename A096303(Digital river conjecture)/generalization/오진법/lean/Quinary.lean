import Quinary.Induction
import Quinary.Blocks
import Quinary.Last

namespace Quinary

/-- Every positive base-five digital river meets the river of 1. -/
theorem statement : Statement := by
  apply conditional base preparation
  intro r
  have := scaleLower (r+1)
  exact arrive (by omega) (through r) (lastBounds r)

/-- Two positive starts, with independent iteration counts. -/
theorem pairwise (x y : Nat) (hx : 1 ≤ x) (hy : 1 ≤ y) : Meet x y := by
  obtain ⟨a,b,h⟩ := statement x hx
  obtain ⟨c,d,g⟩ := statement y hy
  refine ⟨a+d,c+b,?_⟩
  rw [iter_add,iter_add F c,h,g,← iter_add,← iter_add,Nat.add_comm b d]

end Quinary

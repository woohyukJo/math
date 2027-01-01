import Classification.General.PreMeshDepth
import Classification.General.MatchedCells

/-! A short fast comparison on at most half of one leading digit.
The initial clock is unrestricted. The first hit is in the last
cell and includes equality at the deadline. -/
namespace Classification.General.PreMesh

def Word (b g : Nat) (p : Int) : Prop :=
  ∃ (l lo hi : Nat) (x : Nat → Nat),
    1 ≤ l ∧ 2*l+2 ≤ b ∧ lo < hi ∧ (l-1)*b^(meshExtra b+23) < hi ∧ hi ≤ l*b^(meshExtra b+23) ∧
    x lo ≤ (b-1)*(meshExtra b+24)+g ∧ ExactPortion b g lo hi x ∧ PortionPhase b g lo hi x p ∧
    (∀ t, lo ≤ t → t < hi → x t < l*b^(meshExtra b+24)) ∧ l*b^(meshExtra b+24) ≤ x hi

def Words (b g : Nat) (allow : Int → Prop) := ∀ p, allow p → Word b g p

end Classification.General.PreMesh

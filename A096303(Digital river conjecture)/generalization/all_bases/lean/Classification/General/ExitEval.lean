import Classification.General.PeakCheck

/-! Reverse-time arithmetic for the last three-digit cell of a
signed lower comparison. The coefficient a is the reference price
and η is its lift to the actual comparison. -/
namespace Classification.General.ExitEval

open PeakWord

def output (b : Nat) (a : Int) (u v : Nat) : Int :=
  (fast5 b v : Int)-a-sum4 b u

def success (b : Nat) (a : Int) (η u : Nat) (z : Int) : Bool :=
  decide (z+η < 0 ∨ (1 ≤ u ∧ 2*z+η-a-sum4 b (u-1) < 0))

/-- u+1 inputs remain. A negative shadow deficit may require one
more clock if the full lift has not crossed yet. -/
def wins (b : Nat) (a : Int) (η : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | u+1, v =>
    if v < b^5 then
      let z := output b a u v
      if z < 0 then success b a η u z
      else wins b a η u z.toNat
    else false

end Classification.General.ExitEval

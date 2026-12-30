import Classification.General.MatchedCells

/-! The bounded-start input for the large-pivot induction of ShortCarry §1. -/

namespace Classification.General.Matched

/-- The small-pivot estimate, with no restriction on the absolute clocks.
Only the output of the chosen portion needs to be bounded, since the
same hypothesis can be applied to any shorter initial portion. -/
def SmallPeak (b : Nat) (a : Int) (allow : Int → Prop) : Prop :=
  ∀ {c p : Int} {lo hi : Nat} {x : Nat → Nat}, c ≤ a → lo ≤ hi →
    ExactPortion b c lo hi x → allow p → PortionPhase b c lo hi x p →
    x lo ≤ b^6/4 → x hi < 2*b^6

end Classification.General.Matched

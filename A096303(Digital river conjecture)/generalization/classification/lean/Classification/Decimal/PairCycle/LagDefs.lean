import Classification.Decimal.PairCycle.Track

namespace Classification.Decimal.PairCycle

/-- The lag restriction is imposed at clocks ending in two. -/
inductive Lag : Nat → Nat → Nat → Nat → Prop
  | start {i x} (tag : Stamp 3 1 0 i x) : Lag i x i x
  | step {i x j y z} (past : Lag i x j y) (lag : j%10=2 → y<j)
      (le : z+D.s j≤y+D.s y+1)
      (update : Envelope.phase 1 0 (j+1) z=2*Envelope.phase 1 0 j y%9) :
      Lag i x (j+1) z

end Classification.Decimal.PairCycle

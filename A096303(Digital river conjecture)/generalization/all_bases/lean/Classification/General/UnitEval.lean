import Classification.General.PeakSkipRun

/-! Executable short-clock comparisons for the marked groups.
The checked data contain only the reference price and the row keys.
The predicate uses all residues for the two-digit reference and the
actual rotation class for the four-digit comparison. -/
namespace Classification.General.UnitEval

open PeakWord

def floor (b : Nat) := (b-1)*16
def start (b : Nat) := (b-1)*17

structure Job where
  b : Nat
  x : Nat
  ell : Nat
  g : Nat
  a : Int
  ref : Int

def cell (b : Nat) (c p : Int) (entry : Nat) :=
  evaluateAt b (floor b) (max (floor b) entry) c p (b^4) (fast4 b) (b^2)

def reference (b : Nat) (ref : Int) : Bool :=
  (List.range (b-1)).all fun i => decide (cell b ref i (start b) ≤ floor b)

def advance (b : Nat) (a ref : Int) (phase : Nat → Int) (j entry : Nat) :=
  if entry ≤ start b ∧ j+1 = b^2 then floor b
  else if entry ≤ start b ∧ cellCost b a j ≤ ref then start b
  else cell b (cellCost b a j) (phase j) entry

def endHeight (b : Nat) (a ref : Int) (phase : Nat → Int) (first : Nat) :=
  walk (b^4) (advance b a ref phase) (b^2-first) first (start b)

def tags (J : Job) (k j : Nat) : Int := ↑(2^((j*J.b^2+k)%J.ell)*J.x : Nat)

def checked (J : Job) :=
  decide (J.ref ≤ 0) && reference J.b J.ref &&
  (List.range J.ell).all fun k =>
    if k%Nat.gcd J.ell (J.b^4) = J.g then
      decide (endHeight J.b J.a J.ref (tags J k) 0 ≤ floor J.b)
    else true

end Classification.General.UnitEval

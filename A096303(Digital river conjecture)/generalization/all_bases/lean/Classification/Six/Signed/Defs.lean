import Classification.Six.Rows.Tag

namespace Classification.Six.Signed

/-- One step from clock t to t-1. The parameter e is the shift of
    the negative branch's clock, not the drift of a physical river. -/
def step (K e C t : Nat) (y : Int) : Int :=
  if 0≤y then y+R.s y.toNat+C-R.s (t-1)
  else y+K+C-R.s (-1-y).toNat-R.s (t-1+e)

def phase (C t : Nat) (y : Int) : Nat :=
  (2^t*((y-(t:Int)+C+2)%5).toNat)%5

def run (K e C : Nat) : Nat → Int → Int
  | 0,y => y
  | t+1,y => run K e C t (step K e C (t+1) y)

def U (K : Nat) := 6^(K/10)
def W (K : Nat) := 6^(K/25)

def Input (K C p : Nat) (y : Int) :=
  y.natAbs≤W K ∧ phase C (U K) y=p

def Same (K e C p : Nat) :=
  ∀ y z, Input K C p y → Input K C p z → run K e C (U K) y=run K e C (U K) z

def Closing := ∀ L, ∃ l≥L, Same (5*(6^l+11)) 1 0 1

end Classification.Six.Signed

import Classification.General.ExitEval

/-!
A proposed height at each phase of a two-digit clock boundary.
Run the signed recurrence in the cell and check the transition to the
next proposed height. Only the input heights are clipped, preserving
their arithmetic progression. The last test is the existing deficit
comparison at the new coefficient.
-/
namespace Classification.General.WideWitness

def B (b : Nat) := b^2

structure Job where
  b : Nat
  x : Nat
  ell : Nat
  A : Int
  offsets : List Int

def Job.origin (J : Job) (p : Nat) := J.offsets[p%J.ell]?.getD 0

def digit (b x : Nat) := x%b+x/b

def signed (b : Nat) (y : Int) :=
  (digit b (y%↑(B b)).toNat : Int)+y/↑(B b)

def raw (b : Nat) (A : Int) (i : Nat) (y : Int) :=
  y+signed b y+(A-1)-digit b i

def clip (b : Nat) (limit y : Int) :=
  if y ≤ limit then y else limit-(limit-y)%↑(b-1)

def next (b : Nat) (A : Int) (i : Nat) (y : Int) :=
  let z := raw b A i y
  if i+1=B b then z
  else clip b (min ((B b:Int)-1) (↑(i+1 : Nat)+↑(B b)-↑(22*b : Nat))) z

def valid (b i : Nat) (v : Int) :=
  decide ((i:Int)-↑(9*B b : Nat) ≤ v ∧ v+↑(22*b : Nat) ≤ (i:Int)+↑(B b) ∧ v < ↑(B b))

def run (b : Nat) (A target : Int) : Nat → Nat → Int → Bool
  | 0, _, y => decide (target ≤ y)
  | n+1, i, y =>
    if valid b i y then run b A target n (i+1) (next b A i y)
    else false

def debt (b : Nat) (y : Int) := ((↑(6*B b : Nat) : Int)-1-y+↑(B b)).toNat

def phaseTest (J : Job) (p : Nat) :=
  let y := J.origin p
  decide ((y+(J.A-1)-1)%↑(J.b-1) = (↑(2^p*J.x : Nat) : Int)%↑(J.b-1)) &&
    run J.b J.A (↑(B J.b)+J.origin (p+B J.b)) (B J.b) 0 y &&
    ExitEval.wins J.b J.A 0 (6*B J.b) (debt J.b y)

def test (J : Job) := (List.range J.ell).all (phaseTest J)

end Classification.General.WideWitness

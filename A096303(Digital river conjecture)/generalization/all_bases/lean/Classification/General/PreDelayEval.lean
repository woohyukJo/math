import Classification.General.MassGrid

/-! Executable three-digit mass comparisons for FastDelay (3).
Translate the forbidden target H*b^(k+1) to b^(k+2) first.
A cut records both coordinates in units of b^(k-1). -/
namespace Classification.General.PreDelay
open Mass

structure Cut where
  clock : Nat
  height : Nat
  strong : Bool

structure Job where
  b : Nat
  cuts : List Cut

def H (b : Nat) := 3*b/10
def bump (b : Nat) := b-H b
def start (b : Nat) := bump b*b^2+(3*b^2+9)/10

def wt (b : Nat) (strong : Bool) : Weight :=
  if strong then ⟨b-5,b⟩ else ⟨12*b-1,12*b⟩

def T (b : Nat) (z : Weight) := z.q^(b-1)
def G (b : Nat) (z : Weight) := geom z b
def N (b : Nat) (z : Weight) := G b z*z.n^(bump b)
def D (b : Nat) (z : Weight) := T b z*z.q^(bump b)

def validStrong (b : Nat) : Bool :=
  let z := wt b true
  decide (T b z*z.q^(3*b/5) ≤ G b z*z.n^(3*b/5) ∧
    G b z*z.n^(2*b) ≤ T b z*z.q^(2*b))

def segment (b u h : Nat) (c : Cut) : Bool :=
  let z := wt b c.strong
  let mass := cumulative z b 3
  decide (u < c.clock ∧ c.clock ≤ b^2 ∧ h ≤ c.height ∧ c.height < b^3 ∧
    N b z*(mass c.clock-mass u) < D b z*(mass c.height-mass h))

def trace (b : Nat) : Nat → Nat → List Cut → Bool
  | u, h, [] => decide (b^2 ≤ u ∧ h < b^3)
  | u, h, c :: cs => segment b u h c && trace b c.clock c.height cs

def test (J : Job) : Bool := validStrong J.b && trace J.b J.b (start J.b) J.cuts

end Classification.General.PreDelay

import Classification.General.PeakCheck

/-! Integer test for an interval of carry orders. The upper endpoint
gives the entry ceiling and the pre-carry clock length, the lower one
the guaranteed fall per step afterwards. In refined intervals round each
bound down in the required progression before taking a maximum. -/
namespace Classification.General.RecoverEval

open PeakWord

structure Segment where
  last : Nat
  refined : Bool

structure Job where
  b : Nat
  x : Nat
  ell : Nat
  a : Int
  E : Nat
  R : Nat
  first : Nat
  depth : Nat
  parts : List Segment

@[inline] def pair (b u : Nat) :=
  let j := u/b
  let z := u+j+u%b
  if j = 0 then z else max z (j*b-1+(j-1)+(b-1))

/-- All earlier complete two-digit blocks are bounded by the endpoint
of the immediately preceding one. The bound is used only below b^6. -/
@[inline] def whole (b x : Nat) :=
  let q := x/(b*b)
  let u := x%(b*b)
  let y := q*(b*b)+sum4 b q+pair b u
  if q = 0 || 6*(b-1) ≤ u then y
  else max y (q*(b*b)-1+sum4 b (q-1)+2*(b-1))

@[inline] def limit (b : Nat) (refined : Bool) :=
  if refined then b*b*b*b*b else b*b*b*b*b*b

@[inline] def lower (b : Nat) (y tag : Int) := (y-(y-tag)%↑(b-1)).toNat

@[inline] def fast (b x : Nat) :=
  if x < b*b*b*b then fast4 b x else
    let u := x-(b-1)
    let v := x-2*(b-1)
    max (max (x+sum5 b x) (u+sum5 b u)) (v+sum5 b v)

@[inline] def top (b : Nat) (refined : Bool) (v desired : Int) :=
  if refined then fast b (lower b v desired) else whole b v.toNat

@[inline] def double (b : Nat) (refined : Bool) (p : Nat) :=
  if refined then (2*p)%(b-1) else 0

@[inline] def injection (b K : Nat) (refined : Bool) (z : Int) :=
  if refined then (K:Int)-2-2*(z%↑(b-1)) else (K:Int)-2

@[inline] def firstStep (b K : Nat) (refined : Bool) (A : Int) (u p : Nat) (v : Int) :=
  let z := (p:Int)-u-A
  let hi := top b refined v (-1-z)
  max (injection b K refined z) (hi:Int) - A - sum5 b u

def before (b K : Nat) (refined : Bool) (A : Int) : Nat → Nat → Int → Int × Nat
  | 0, p, v => (v,p)
  | u+1, p, v =>
    if v.toNat < limit b refined then
      before b K refined A u (double b refined p) (firstStep b K refined A u p v)
    else (↑(limit b refined),p)

@[inline] def nextStep (b K : Nat) (refined : Bool) (A : Int) (j p : Nat) (v : Int) :=
  let hi := top b refined v (A-2-j-p)
  (hi:Int)+1-K-A+sum5 b j

def after (b K : Nat) (refined : Bool) (A : Int) : Nat → Nat → Nat → Int → Bool
  | 0, _, _, v => decide (v < 0)
  | len+1, j, p, v =>
    if v < 0 then true
    else if v.toNat < limit b refined then
      after b K refined A len (j+1) (double b refined p) (nextStep b K refined A j p v)
    else false

def trial (J : Job) (lo hi : Nat) (refined : Bool) (p : Nat) :=
  let K := (J.b-1)*hi
  let (v,d) := before J.b K refined J.a (K+J.E) p (-1)
  after J.b ((J.b-1)*lo) refined J.a J.R 0 d v

def interval (J : Job) (lo : Nat) (s : Segment) :=
  decide (lo ≤ s.last ∧ (J.b-1)*s.last+J.E ≤ J.b^5) &&
    if s.refined then
      (List.range J.ell).all (fun i => trial J lo s.last true (2^i*J.x%(J.b-1)))
    else trial J lo s.last false 0

def sweep (J : Job) : Nat → List Segment → Bool
  | lo, [] => decide (J.b^J.depth ≤ (J.b-1)*lo)
  | lo, s :: rest => interval J lo s && sweep J (s.last+1) rest

def checked (J : Job) :=
  decide (11 ≤ J.b ∧ J.R ≤ 2*J.b ∧ J.R ≤ J.b^5) &&
  sweep J J.first J.parts

end Classification.General.RecoverEval

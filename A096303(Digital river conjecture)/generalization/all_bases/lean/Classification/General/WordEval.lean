import Classification.General.ExitTable

/-!
Signed words in deficit coordinates. M-1-v is the signed height in
a four-digit word, including its negative part. The input v is rounded
up along its own progression before each step. The sentinel b^5 always
fails the terminal test.
-/
namespace Classification.General.LowerWord
open PeakWord ExitEval

def gate (b clearance allowance delay t : Nat) :=
  if t ≤ delay then b^4-1 else max (clearance-1) (b^4-1-(t+allowance))

def raiseTo (D H v : Nat) :=
  if H ≤ v then v else H + (D-(H-v)%D)%D

def next (b : Nat) (a : Int) (t v : Nat) :=
  fast5 b v + (-a).toNat - (sum4 b (b^4-1-t) + a.toNat)

def walk (b : Nat) (a : Int) (C E R limit : Nat) : Nat → Nat → Nat → Nat
  | 0, _, v => v
  | n+1, t, v =>
    let w := raiseTo (b-1) (gate b C E R t) v
    if w < limit then walk b a C E R limit n (t+1) (next b a t w)
    else b^5

def accept (J : Job) (limit t v goal : Nat) :=
  let z := walk J.b J.a (J.h*(J.b-1)+J.b/3) (J.e*J.b^2) (J.j*J.b) limit
    (J.b^3) t v
  decide (goal < J.b^5 ∧ z ≤ goal ∧ z%(J.b-1)=goal%(J.b-1))

def init (J : Job) (k : Nat) := J.entry[k/J.groups]?.getD 0

def point (J : Job) (t : Nat) (z : Int) :=
  ((↑(J.b^4 : Nat) : Int)-1-t-z).toNat

def index (J : Job) (k : Nat) := (k+J.b^3)%J.ell

def firstCell (J : Job) (k : Nat) :=
  accept J (J.b^5) 0 (point J 0 (init J k)) (point J (J.b^3) (J.offset (index J k)))

def middleCell (J : Job) (k : Nat) :=
  accept J (J.b^4) (J.b^3) (point J (J.b^3) (J.offset k))
    (point J (2*J.b^3) (J.offset (index J k)))

def lastCell (J : Job) (k : Nat) :=
  accept J (J.b^5) (J.b^4-J.b^3) (J.deficit k) (point J (J.b^4) (init J (index J k)))

def atPhase (J : Job) (k : Nat) :=
  (if k%J.groups = J.g then firstCell J k else true) &&
  (if k%J.stride = J.g%J.stride then middleCell J k else true) &&
  (if (k+J.b^3)%J.groups = J.g then lastCell J k else true)

def check (J : Job) := (List.range J.ell).all (atPhase J)

end Classification.General.LowerWord

import Classification.General.PeakSkipRun

/-! The small executable part of the optional peak audit. These boolean
tests are definitionally the checks in PeakSkipRotations, as proved by
PeakBatch. Keeping this module independent of the row database avoids
loading the whole database in every arithmetic worker. -/
namespace Classification.General.PeakBatch

open PeakWord

structure Reference where
  b : Nat
  a : Int
  ref : Int

structure Entry where
  x : Nat
  ell : Nat
  refs : List Nat

structure Part where
  choices : List Reference
  entries : List Entry

def Reference.check (c : Reference) : Bool :=
  decide (c.ref ≤ c.a) && shortTest c.b c.a c.ref &&
    shortTest c.b c.a (c.a - ↑(2*(c.b-1) : Nat))

def rotations (c : Reference) (e : Entry) (g : Nat) : Bool :=
  let count := Nat.gcd e.ell (c.b^4)
  (List.range e.ell).all fun k =>
    if k%count = g%count then
      decide (skipResult c.b c.a c.ref (fun j => ↑(2^((j*c.b^2+k)%e.ell) * e.x : Nat)) ≤ floor c.b c.a)
    else true

def slot (choices : List Reference) (e : Entry) (pair : Nat × Nat) : Bool :=
  match choices[pair.1]? with
  | none => false
  | some c => rotations c e pair.2

def Part.test (p : Part) : Bool :=
  p.choices.all Reference.check &&
    p.entries.all (fun e => e.refs.zipIdx.all (slot p.choices e))

/-- A failing slot may be located independently of the proof application. -/
def Part.failures (p : Part) : List (Nat × Nat × Nat) :=
  (p.choices.zipIdx.filterMap fun (c, idx) => if c.check then none else some (0, idx, c.b)) ++
  (p.entries.zipIdx.flatMap fun (e, i) =>
    e.refs.zipIdx.filterMap fun pair =>
      if slot p.choices e pair then none else some (i+1, pair.2, pair.1))

end Classification.General.PeakBatch

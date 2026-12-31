import Classification.General.UnitInputs

/-! Executable tests for a single losing phase. The front retains
only values above the restart allowance. When new entries cease,
a return to that allowance is handled by the suffix comparison. -/
namespace Classification.General.SeedEval

open PeakWord UnitEval

structure Case where
  job : Job
  pick : Nat
  survivor : Nat

def label (J : Job) (pick t : Nat) : Int := ↑(2^((t+pick)%J.ell)*J.x : Nat)

def startCell (J : Job) := (J.a+1-J.ref).toNat

def fresh (J : Job) (pick t : Nat) :=
  let b := J.b
  let h := resumeHeight b (UnitEval.floor b) t (J.a+1) (label J pick t)
  [h,h-(b-1),h-2*(b-1)]

def push (b plus minus : Nat) (xs : List Nat) (z : Nat) : List Nat :=
  let y := z+sum4 b z+plus-minus
  if y ≤ UnitEval.floor b || xs.contains y then xs else y::xs

def forward (J : Job) (pick t : Nat) (xs : List Nat) : List Nat :=
  let b := J.b
  let a := J.a+1
  let incoming := if t < startCell J*b^2 then fresh J pick t ++ xs else xs
  incoming.foldl (push b a.toNat (sum4 b t+(-a).toNat)) []

def scan (C : Case) : Nat → Nat → List Nat → Bool
  | 0, _, xs => xs.all fun z => decide (z ≤ UnitEval.start C.job.b ∨ z = C.survivor)
  | n+1, t, xs =>
    if xs.all (fun z => decide (z < C.job.b^4)) then
      scan C n (t+1) (forward C.job C.pick t xs)
    else false

def trace (b plus minus : Nat) : Nat → Nat → Nat → Bool
  | 0, _, z => decide (z ≤ UnitEval.floor b)
  | n+1, t, z =>
    if z ≤ UnitEval.floor b then true
    else if z < b^5 then trace b plus minus n (t+1) (z+sum5 b z+plus-(sum5 b t+minus))
    else false

def upper (J : Job) (pick first : Nat) : Bool :=
  decide (endHeight J.b (J.a+1) J.ref (tags J pick) first ≤ UnitEval.floor J.b)

def begins (C : Case) : Bool :=
  let J := C.job
  let a := J.a+1
  let b := J.b
  if C.survivor = 0 then upper J C.pick 0
  else decide (startCell J < b ∧ C.survivor < b^4) &&
    upper J C.pick (startCell J) && upper J C.pick b && scan C (b^3) 0 [] &&
    if b = 127 then true
    else trace b a.toNat (-a).toNat (b^5-b^3) (b^3) C.survivor

end Classification.General.SeedEval

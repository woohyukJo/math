import Classification.Six.Signed.Defs

namespace Classification.Six.Signed.Seed

/-- Code 650+y represents y. Reserve zero as an absorbing error code.
    The nonzero range used in the computation lies inside the domain
    of the six-digit formula. -/
def encodeStep (j r : Nat) :=
  if r=0 ∨ 46000≤r then 0
  else if 650≤r then r+dig (r-650)-dig j
  else r+1294-dig (649-r)-dig j

/-- Merge equal consecutive outputs before the following tick. -/
def collect (j prev : Nat) : List Nat → List Nat
  | [] => [prev]
  | r::xs =>
    let v := encodeStep j r
    if prev=v then collect j v xs else prev::collect j v xs

def image (j : Nat) : List Nat → List Nat
  | [] => []
  | r::xs => collect j (encodeStep j r) xs

def scan : Nat → Nat → List Nat → List Nat
  | 0,_,xs => xs
  | n+1,t,xs => scan n (t-1) (image (t-1) xs)

def starts := (List.range 507).map fun r => 5+5*r

end Classification.Six.Signed.Seed

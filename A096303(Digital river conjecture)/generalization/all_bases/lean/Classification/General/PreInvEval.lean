import Init

/-! The numerical inverse test for pre-hold speed labels.
A state is the list of possible deficits on the preceding clock.
Any excess width is treated as survival. A coefficient is only
excluded after the list has become empty on one required phase. -/
namespace Classification.General.PreInv

def sum4 (b y : Nat) := y%b + y/b%b + y/(b*b)%b + y/(b*b*b)

def phase (b x ell p j : Nat) :=
  2^((p+ell*(j+1)-j)%ell)*x%(b-1)

def residue (b x ell p a j : Nat) :=
  (a-1+j+(b-1)-phase b x ell p j)%(b-1)

def initial (b x ell p a : Nat) :=
  let v := residue b x ell p a 0
  [v,v+(b-1)].filter (fun z => decide (z+sum4 b z+1 ≤ b-1+a))

def preimages (b r y : Nat) :=
  (List.range 5).filterMap fun k =>
    let z := y-(r+(b-1)*k)
    if z+sum4 b z = y then some z else none

def step (b x ell p a j : Nat) (xs : List Nat) :=
  let r := residue b x ell p a j
  let height := b-1+a+sum4 b j
  xs.flatMap fun z => preimages b r (z+height)

def survives (b x ell p a : Nat) : Nat → Nat → List Nat → Bool
  | 0, _, xs => !xs.isEmpty
  | n+1, j, xs =>
    if xs.isEmpty then false
    else if 64 < xs.length then true
    else survives b x ell p a n (j+1) (step b x ell p a (j+1) xs)

def quick (b x ell G i a : Nat) :=
  (List.range ell).all fun p =>
    if (p+1)%G = i then
      let f := phase b x ell p 0
      decide (f ≤ a ∨ b-1+a ≤ 2*f+1)
    else true

def supported (b x ell G i a : Nat) :=
  (List.range ell).all fun p =>
    if (p+1)%G = i then
      survives b x ell p a (80*b) 0 (initial b x ell p a)
    else true

def coefficient (b x ell G i floor a fee : Nat) (labels : List Nat) :=
  if (labels.contains fee && decide (fee ≤ a)) || a < 6 || a < floor then true
  else !(quick b x ell G i a &&
    (supported b x ell G i a || supported b x ell G i (a+1)))

def group (b x ell G i floor low fee : Nat) (labels : List Nat) :=
  (List.range (low+3)).all fun a => coefficient b x ell G i floor a fee labels

def row (b x ell G low : Nat) (speed : List Nat) (later : List (List Nat)) :=
  (List.range G).all fun i =>
    group b x ell G i (speed[i]?.getD 0) low (later.flatten.head?.getD b) (later[i]?.getD [])

end Classification.General.PreInv

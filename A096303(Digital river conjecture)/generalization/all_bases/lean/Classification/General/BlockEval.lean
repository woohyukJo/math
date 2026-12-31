import Init

/-!
Integer loop for the finite graph. Only natural numbers occur in
the inner word. A word of length n starts at slot b-n, with e equal
to cut + slot - delta. The payment index increases by one at every
step, including at a carry. An upper exit has destination P.
-/
namespace Classification.General.Block

structure Job where
  b : Nat
  x : Nat
  ell : Nat
  k : Nat
  W : Nat
  S : Nat
  C : Nat
  cut : Nat
  slot : Option Nat
  deriving Repr

def Job.P (J : Job) := J.b^J.k
def Job.low (J : Job) := (J.k+8)*(J.b-1)
def Job.high (J : Job) := (J.k+9)*(J.b-1)
def Job.jump (J : Job) := J.b*(8*(J.b-1))

namespace Eval

/-- Candidates are read by the verifier from these three arrays.
The numerical checks below do not rely on how the arrays were built. -/
structure Tables where
  step : Array Nat
  pay : Array Nat
  phase : Array Nat

def build (J : Job) : Tables := Id.run do
  let mut step := Array.emptyWithCapacity J.P
  for x in [:J.P] do
    let d := if x == 0 then 0 else
      step[x/J.b]?.getD 0 - J.cut - x/J.b + x%J.b
    step := step.push (x+d+J.cut)
  let mut pay := Array.emptyWithCapacity (J.cut+J.high+1)
  for i in [:J.cut+J.high+1] do
    let h := if i ≤ J.cut then
        J.S*J.b^(J.cut-i)/(J.b-1)^(J.cut-i)
      else J.S*(J.b-1)^(i-J.cut)/J.b^(i-J.cut)
    pay := pay.push h
  let mut phase := Array.emptyWithCapacity J.ell
  for i in [:J.ell] do
    phase := phase.push (2^i*J.x%(J.b-1))
  return ⟨step,pay,phase⟩

@[inline] def atNode (J : Job) (table : Array Nat) (x i : Nat) :=
  if x < J.W then 0 else min J.C (table[x*J.ell+i]?.getD 0)

@[inline] def allowed (J : Job) (i u : Nat) : Bool :=
  match J.slot with
  | none => true
  | some g => i == (g+u)%J.ell

/-- First positive representative of x + cut - 1 - d_i. -/
@[inline] def first (J : Job) (t : Tables) (x i : Nat) :=
  1 + (((x : Int)+J.cut-2-↑(t.phase[i]?.getD 0)) % ↑(J.b-1 : Nat)).toNat

/-- If the transition leaves through zero or its price is already
sufficient, the cap is a harmless terminal answer. -/
def walk (step pay : Array Nat) (P C : Nat) : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, x, _, z => (x,z)
  | n+1, x, e, z =>
    let paid := z + pay[e]?.getD 0
    if C ≤ paid then (P,C)
    else
      let y := step[x]?.getD 0
      if y < e then (P,C)
      else if P ≤ y-e then (P,paid)
      else walk step pay P C n (y-e) (e+1) paid

@[specialize] def allBelow (test : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => if test n then allBelow test n else false

def target (J : Job) (table : Array Nat) (z : Nat × Nat) (i : Nat) :=
  if J.P ≤ z.1 then J.C else atNode J table z.1 i

def point (J : Job) (t : Tables) (table : Array Nat) (x u i : Nat) : Bool :=
  if allowed J i u then
    let start := atNode J table x i
    if J.C ≤ start then true
    else
      let init := first J t x i
      let top := J.cut + u + J.low
      let finish := (i+(J.b-u))%J.ell
      let P := J.P
      allBelow (fun j =>
        let e := init + j*(J.b-1)
        if e ≤ top then
          let z := walk t.step t.pay P J.C (J.b-u) x e start
          decide (target J table z finish ≤ z.2)
        else true) (top/(J.b-1)+1)
  else true

def edges (J : Job) (t : Tables) (table : Array Nat) : Bool :=
  allBelow (fun x => allBelow (fun u => allBelow (point J t table x u) J.ell)
    (if x < J.W then J.b else 1)) J.P

def rowMax (J : Job) (table : Array Nat) (x : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => max (atNode J table x n) (rowMax J table x n)

def earlierMax (J : Job) (table : Array Nat) (x h : Nat) :=
  if J.jump ≤ x then max h (rowMax J table (x-J.jump) J.ell) else h

def ordered (J : Job) (table : Array Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n+1, x, h =>
    let h' := earlierMax J table x h
    if allBelow (fun i => decide (h' ≤ atNode J table x i)) J.ell
    then ordered J table n (x+1) h' else false

end Eval
end Classification.General.Block

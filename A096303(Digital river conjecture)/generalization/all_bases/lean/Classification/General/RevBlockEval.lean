import Classification.General.BlockSearch
import Classification.General.MassGrid

/-!
The same priority queue as in the forward direction proposes a table.
For a reverse edge there is a single slot, the index of the payment
is cut-δ, and the successor phase is i+1. The whole set of inequalities
is checked independently of the proposal.
-/
namespace Classification.General.RevBlock.Eval

open Block Block.Eval Mass

def jump (J : Job) := 8*(J.b-1)

@[inline] def base (J : Job) (t : Tables) (x i : Nat) :=
  1+(x+J.cut+t.phase[i]?.getD 0)%(J.b-1)

def farMax (J : Job) (table : Array Nat) (x h : Nat) :=
  if jump J ≤ x then max h (rowMax J table (x-jump J) J.ell) else h

def order (J : Job) (table : Array Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n+1, x, h =>
    let h' := farMax J table x h
    if allBelow (fun i => decide (h' ≤ atNode J table x i)) J.ell
    then order J table n (x+1) h' else false

def point (J : Job) (t : Tables) (table : Array Nat) (x i : Nat) : Bool :=
  let p := atNode J table x i
  if J.C ≤ p then true else
    let init := base J t x i
    let top := J.cut + J.low
    let dest := (i+1)%J.ell
    let y := t.step[x]?.getD 0
    let P := J.P
    allBelow (fun j =>
      let e := init+j*(J.b-1)
      if e ≤ top ∧ e ≤ y then
        let target := if P ≤ y-e then J.C else atNode J table (y-e) dest
        decide (target ≤ p+t.pay[e]?.getD 0)
      else true) (top/(J.b-1)+1)

def edges (J : Job) (t : Tables) (table : Array Nat) :=
  allBelow (fun x => allBelow (point J t table x) J.ell) J.P

def targets (J : Job) (t : Tables) (q : Search.Heap) (x i z : Nat) : Search.Heap := Id.run do
  let mut st := q
  let init := base J t x i
  let top := J.cut+J.low
  let dst := (i+1)%J.ell
  let y := t.step[x]?.getD 0
  let P := J.P
  for j in [:top/(J.b-1)+1] do
    let e := init+j*(J.b-1)
    if top < e || y < e then break
    if y-e < P then
      st := Search.offer st ((y-e)*J.ell+dst) (z+t.pay[e]?.getD 0)
  return st

def propose (J : Job) (t : Tables) : Array Nat := Id.run do
  let mut st := Search.empty J
  for x in [:J.W] do
    for i in [:J.ell] do
      st := Search.offer st (x*J.ell+i) 0
  let mut tail := J.W
  let skip := jump J
  for _ in [:J.P*J.ell] do
    if st.size == 0 then break
    let v := st.heap[1]?.getD 0
    let value := st.dist[v]?.getD J.C
    st := Search.pop st v
    let x := v/J.ell
    st := targets J t st x (v%J.ell) value
    if tail+skip ≤ x then
      for y in [tail:x-skip+1] do
        for i in [:J.ell] do
          st := Search.offer st (y*J.ell+i) value
      tail := x-skip+1
  return st.dist

def accepts (J : Job) : Bool :=
  let t := build J
  let table := propose J t
  order J table J.P 0 0 && edges J t table

/-- One graph is reused at all labels of a negative stable cycle. -/
structure Task where
  job : Job
  grids : List (Int × Nat)

def scalar (J : Job) (a : Int) (w : Nat) : Bool :=
  let b := J.b
  let k := J.k
  let z : Weight := ⟨b-1,b⟩
  let G := geom z b
  let T := b^(b-1)
  let F := (G-T)*(G^2-T^2)
  let D := b^a.toNat*(b-1)^(-a).toNat
  let N := (b-1)^a.toNat*b^(-a).toNat
  let α := F*D*J.C*T^2
  let γ := F*N*J.S*G^2
  let ρ := D*J.C*(F-T^3)*T^2
  let beta := if b < 32 then 975 else 990
  let first := if b < 22 then b^2 else b
  decide (2 ≤ k ∧ k ≤ 3) &&
    allBelow (fun j =>
      if first ≤ j then
        let x := (j+2+(b^(k-2)-1))/b^(k-2)
        let y := (beta*b^(3-k)*j)/1000
        let u := j+1+w
        decide (x ≤ b^4 ∧ y ≤ b^4 ∧ u ≤ b^4 ∧
          α*cumulative z b 4 x + γ*cumulative z b 4 u < ρ*cumulative z b 4 y)
      else true) (first*b)

def validate (t : Task) :=
  accepts t.job && t.grids.all (fun aw => scalar t.job aw.1 aw.2)

end Classification.General.RevBlock.Eval

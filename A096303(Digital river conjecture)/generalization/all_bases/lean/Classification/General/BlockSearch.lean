import Classification.General.BlockEval

/-!
Proposal only. This bounded exploration is not part of the soundness
proof of the checker. Every edge and price of the resulting potential
is checked again using Block.Eval.
-/
namespace Classification.General.Block.Search

open Eval

structure Heap where
  dist : Array Nat
  pos : Array Nat
  heap : Array Nat
  size : Nat

def empty (J : Job) : Heap :=
  let n := J.P*J.ell
  ⟨Array.replicate n J.C,Array.replicate n 0,Array.replicate (n+1) 0,0⟩

def offer (Q : Heap) (v value : Nat) : Heap := Id.run do
  let ⟨d,p,h,n⟩ := Q
  if d[v]?.getD 0 ≤ value then return ⟨d,p,h,n⟩
  let d := d.setIfInBounds v value
  let index := p[v]?.getD 0
  let size := if index == 0 then n+1 else n
  let mut i := if index == 0 then size else index
  let mut pos := p
  let mut heap := h
  for _ in [:64] do
    if i ≤ 1 then break
    let parent := heap[i/2]?.getD 0
    if d[parent]?.getD 0 ≤ value then break
    heap := heap.setIfInBounds i parent
    pos := pos.setIfInBounds parent i
    i := i/2
  return ⟨d,pos.setIfInBounds v i,heap.setIfInBounds i v,size⟩

/-- Passing the root explicitly ensures that its read precedes mutation.
Otherwise a retained reference can force a full heap copy on each pop. -/
@[noinline] def pop (Q : Heap) (v : Nat) : Heap := Id.run do
  let ⟨d,p,h,n⟩ := Q
  let y := h[n]?.getD 0
  let price := d[y]?.getD 0
  let mut i := 1
  let mut pos := p
  let mut heap := h
  for _ in [:64] do
    let left := i*2
    if n ≤ left then break
    let l := heap[left]?.getD 0
    let right := left+1
    let r := heap[right]?.getD 0
    let j := if right < n && d[r]?.getD 0 < d[l]?.getD 0 then right else left
    let z := heap[j]?.getD 0
    if price ≤ d[z]?.getD 0 then break
    heap := heap.setIfInBounds i z
    pos := pos.setIfInBounds z i
    i := j
  return ⟨d,(pos.setIfInBounds y i).setIfInBounds v 0,heap.setIfInBounds i y,n-1⟩

def targets (J : Job) (t : Tables) (q : Heap) (x i u z : Nat) : Heap := Id.run do
  if !allowed J i u then return q
  let mut st := q
  let init := first J t x i
  let top := J.cut + u + J.low
  let dst := (i+(J.b-u))%J.ell
  let P := J.P
  for j in [:top/(J.b-1)+1] do
    let e := init+j*(J.b-1)
    if top < e then break
    let out := walk t.step t.pay P J.C (J.b-u) x e z
    if out.1 < P then
      st := offer st (out.1*J.ell+dst) out.2
  return st

def propose (J : Job) (t : Tables) : Array Nat := Id.run do
  let mut st := empty J
  for x in [:J.W] do
    for i in [:J.ell] do
      st := offer st (x*J.ell+i) 0
      for u in [1:J.b] do
        st := targets J t st x i u 0
  let mut tail := J.W
  let jump := J.jump
  for _ in [:J.P*J.ell] do
    if st.size == 0 then break
    let v := st.heap[1]?.getD 0
    let value := st.dist[v]?.getD J.C
    st := pop st v
    let x := v/J.ell
    st := targets J t st x (v%J.ell) 0 value
    if tail+jump ≤ x then
      for z in [tail:x-jump+1] do
        for i in [:J.ell] do
          st := offer st (z*J.ell+i) value
      tail := x-jump+1
  return st.dist

def accepts (J : Job) : Bool :=
  let t := Eval.build J
  let table := propose J t
  Eval.ordered J table J.P 0 0 && Eval.edges J t table

end Classification.General.Block.Search

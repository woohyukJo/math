import Classification.General.OrderedBatch

/-!
Parameter-only reconstruction for the large ordered certificates. Relaxation
rounds each power down on the original millionth grid. Soundness uses the
full exact edge checker on the final table, independently of how it was
obtained or how many iterations it needed.
-/
namespace Classification.Native.OrderedCharge

open General General.OrderedCharge General.OrderedCharge.Batch

private def scale := 1000000

private def tables (b : Nat) : Array Nat := Id.run do
  let mut arr := Array.replicate (23*b+1) 0
  arr := arr.setIfInBounds (8*b) scale
  let mut x := scale
  for i in [1:8*b+1] do
    x := x*b/(b-1)
    arr := arr.setIfInBounds (8*b-i) x
  x := scale
  for i in [1:15*b+1] do
    x := x*(b-1)/b
    arr := arr.setIfInBounds (8*b+i) x
  return arr

/-- Each update solves one outgoing inequality for its source. With
    signed row movement l=k−M the destination residue is d+w+1−l, and
    the quoted exponent is p+2*w−b*l−v. The 8*b shift keeps price
    indices nonnegative throughout the checked domain. -/
def recover (a : Job) : Array Nat :=
  let r := a.row
  let p := a.p
  let M := a.M
  let b := r.b
  let T := if M ≤ 5 then 4 else 5
  let prices := tables b
  let H : Array Nat := Id.run do
    let mut H := Array.replicate (b*b) 0
    for _ in [0:80] do
      let mut changed := false
      for h in [0:r.ell] do
        let d := 2^(r.ell-1-h)*r.x % (b-1)
        let d' := 2*d % (b-1)
        for w in [0:b] do
          let old := H[d*b+w]?.getD 0
          let mut best := old
          for s in [0:M+T] do
            let k := s+1
            let v := (d+w+M+2*(b-1)-s)%(b-1)
            let offset := (8+M)*b+p+2*w-b*k
            let val := k*scale + (H[d'*b+v]?.getD 0)
            best := max best (val - (M*scale+prices[offset-v]?.getD 0))
            if v == 0 then
              let val' := k*scale + (H[d'*b+b-1]?.getD 0)
              best := max best (val' - (M*scale+prices[offset-(b-1)]?.getD 0))
          if old < best then
            H := H.setIfInBounds (d*b+w) best
            changed := true
      if !changed then break
    return H
  H

/-- Return a data record to ensure the table is constructed once per job. -/
def candidate (a : Job) : Data :=
  let cells := recover a
  a.table (fun d w => cells[d*a.b+w]?.getD 0)

def verify (a : Job) := General.OrderedCharge.check a.row (candidate a) a.j

theorem add_verified {a : Job} {jobs : List Job} (ok : verify a = true)
    (tail : Verified jobs) : Verified (a :: jobs) :=
  Batch.cons ⟨(candidate a).H, ok⟩ tail

end Classification.Native.OrderedCharge

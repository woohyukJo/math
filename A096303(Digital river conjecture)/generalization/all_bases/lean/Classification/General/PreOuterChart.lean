import Classification.General.PreOuterClock

/-!
The long reset word in coordinates w = (b-4)b^H + X. At local
clock zero the carry in the preceding clock has a separate price.
-/
namespace Classification.General.Physical.Pre.Outer

open Matched Launch
variable {b h H q v j T i w : Nat} {C : Int} {X : Nat → Int}
  {allow : Int → Prop}

def update (b H L : Nat) (a : Int) (i w : Nat) :=
  let Y := pivotHeight b H
  if w < Y then Chart.positive b a i w
  else if i=0 then Chart.positive b a 0 (w-Y) + L - ↑((b-1)*H : Nat)
  else Chart.positive b (a-1) (i-1) (w-Y) + L

def localPrice (C : Int) (j q v : Nat) := C+j-q+4+v

def atClock (b H h q v : Nat) (X : Nat → Int) (i : Nat) :=
  X (origin b H h q v+i) + ↑(pivotHeight b H : Nat)

theorem eq_price (b H : Nat) :
    pivotHeight b H + (b-4) + (b-1)*H = Scale.level b H := by
  unfold pivotHeight Scale.level
  omega

theorem Grid.ordinary (G : Grid b H h q v) (hi : i < b^H)
    (now : atClock b H h q v X i = w) (before : w < pivotHeight b H)
    (step : X (origin b H h q v+i+1) =
      Chart.raw b ((b-1)*h) (C+j) ⟨origin b H h q v+i,X (origin b H h q v+i)⟩) :
    atClock b H h q v X (i+1) = Chart.positive b (localPrice C j q v) i w := by
  have hb := G.base
  unfold atClock at now ⊢
  have neg : X (origin b H h q v+i) < 0 := by omega
  have clock := G.next hi
  have space := pivot_complement hb before
  have full : (b-1)*(h-1)+(b-1)=(b-1)*h := by
    have := G.height
    rw [← Nat.mul_succ,show (h-1).succ=h by omega]
  rw [Nat.mul_succ] at space
  simp only [Chart.raw,if_neg (Int.not_le.mpr neg),Chart.negative] at step
  rw [show (-1-X (origin b H h q v+i)).toNat=pivotHeight b H-1-w by omega] at step
  rw [← Nat.add_assoc]
  unfold Chart.positive localPrice
  omega

theorem Grid.reset (G : Grid b H h q v) (strip : Scale.Strip b H h)
    (hi : i < b^H) (now : atClock b H h q v X i = w) (over : pivotHeight b H ≤ w)
    (step : X (origin b H h q v+i+1) =
      Chart.raw b ((b-1)*h) (C+j) ⟨origin b H h q v+i,X (origin b H h q v+i)⟩) :
    atClock b H h q v X (i+1) = update b H (Scale.L b H h) (localPrice C j q v) i w := by
  have hb := G.base
  have budget := strip.balance
  have scale := eq_price b H
  have full : (b-1)*(h-1)+(b-1)=(b-1)*h := by
    have := G.height
    rw [← Nat.mul_succ,show (h-1).succ=h by omega]
  unfold atClock at now ⊢
  have pos : 0 ≤ X (origin b H h q v+i) := by omega
  simp only [Chart.raw,if_pos pos,Chart.positive] at step
  rw [show (X (origin b H h q v+i)).toNat=w-pivotHeight b H by omega] at step
  rw [← Nat.add_assoc]
  simp only [update,if_neg (Nat.not_lt.mpr over),localPrice,Chart.positive]
  cases i with
  | zero =>
    have clock := G.zero
    simp only [Nat.add_zero] at step now ⊢
    simp only [ite_true,digits_zero]
    omega
  | succ i =>
    have clock := G.next (Nat.lt_of_succ_lt hi)
    rw [← Nat.add_assoc] at step now
    simp only [Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,← Nat.add_assoc]
    omega

theorem Grid.move (G : Grid b H h q v) (strip : Scale.Strip b H h)
    (start : T ≤ origin b H h q v) (run : Free b h (C+j) allow X T (b^h))
    (hi : i < b^H) (now : atClock b H h q v X i = w) :
    atClock b H h q v X (i+1) = update b H (Scale.L b H h) (localPrice C j q v) i w := by
  have hc := G.close
  have bound := G.room
  have width := Nat.le_mul_of_pos_left (b^H) (show 0 < v+1 by omega)
  have step := run.steps (origin b H h q v+i) (by omega) (by omega)
  by_cases hit : w < pivotHeight b H
  · simp only [update,if_pos hit]
    exact G.ordinary hi now hit step
  exact G.reset strip hi now (Nat.le_of_not_gt hit) step

end Classification.General.Physical.Pre.Outer

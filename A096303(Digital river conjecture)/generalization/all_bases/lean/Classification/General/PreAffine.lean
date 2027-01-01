import Classification.General.PreShifts

/-!
At the last negative input before the full clock boundary, writing
w = (b-4)b^H + X gives an affine expression for the next height.
Only w and the price drop enter the offset.
-/
namespace Classification.General.Physical.Pre
open Launch Matched HeightRows

variable {r : Obstruction.Row} {D : Requests.Data} {b H h j q w T i : Nat} {X : Nat → Int}

def pivotHeight (b H : Nat) := (b-4)*b^H

theorem pivot_complement (hb : 128 ≤ b) (top : w < pivotHeight b H) :
    digits b (pivotHeight b H-1-w)+digits b w+4 = (b-1)*(H+1) := by
  have base : 2 ≤ b := by omega
  have full : b^(H+1) = 4*b^H+pivotHeight b H := by
    rw [pivotHeight,← Nat.add_mul,Nat.add_sub_of_le (by omega : 4 ≤ b),Nat.pow_succ']
  have main := digits_complement base (H+1) w (by omega)
  have eq : b^(H+1)-1-w=4*b^H+(pivotHeight b H-1-w) := by omega
  have price := digits_top (h:=H+1) (q:=4) (t:=pivotHeight b H-1-w) base (by omega)
    (by rw [Nat.add_sub_cancel];omega)
  rw [Nat.add_sub_cancel] at price
  rw [eq,price] at main
  omega

def offset (b H : Nat) (C : Int) (w u : Nat) :=
  (↑(w+digits b w : Nat) : Int)+C-u-↑(Scale.level b H : Nat)

theorem affine (hb : 128 ≤ r.b) (hh : 1 ≤ h) (start : T < cut r.b h q)
    (order : j ≤ q) (space : q+1 < r.b)
    (run : Free r.b h (D.C+j) (Group r i) X T (r.b^h))
    (top : w < pivotHeight r.b H)
    (value : X (cut r.b h q-1)+↑(pivotHeight r.b H : Nat) = w) :
    X (cut r.b h q) = ↑((r.b-1)*h : Nat)+offset r.b H D.C w (q-j) := by
  have neg : X (cut r.b h q-1) < 0 := by omega
  have high : cut r.b h q ≤ r.b^h := by
    have step := Nat.mul_le_mul_right (r.b^(h-1)) (Nat.le_of_lt space)
    rwa [← Nat.pow_succ',show (h-1).succ=h by omega] at step
  have update := run.steps (cut r.b h q-1) (by omega) (by omega)
  have last : cut r.b h q-1+1=cut r.b h q := by omega
  rw [last] at update
  simp only [Chart.raw,if_neg (Int.not_le.mpr neg),Chart.negative,last] at update
  have d : digits r.b (cut r.b h q) = q+1 := by
    rw [cut,digits_shift (by omega),digits_small (by omega) _ space]
  rw [d,show (-1-X (cut r.b h q-1)).toNat=pivotHeight r.b H-1-w by omega] at update
  have comp := pivot_complement hb top
  rw [Nat.mul_succ] at comp
  unfold offset Scale.level
  rw [← show pivotHeight r.b H=(r.b-4)*r.b^H from rfl]
  omega

theorem positive (hb : 128 ≤ r.b) (cov : Requests.Covered r D)
    (strip : Scale.Strip r.b H h) (low : Scale.L r.b H h+r.b ≤ w)
    (cheap : D.floorMin ≤ D.C+j-q) (order : j ≤ q) :
    0 ≤ (↑((r.b-1)*h : Nat) : Int)+offset r.b H D.C w (q-j) := by
  have floor := cov.shape.2.2.2.2.2.1
  have := strip.balance
  unfold offset
  omega

theorem size_offset (hb : 128 ≤ b) (hh : 1 ≤ H) {C : Int} (cap : C.natAbs ≤ b)
    (top : w < pivotHeight b H) (small : i < b) : (offset b H C w i).natAbs ≤ b^(H+2) := by
  have base : 2 ≤ b := by omega
  have full : b ≤ b^H := by
    simpa using Nat.pow_le_pow_right (show 0 < b by omega) hh
  have high := pow_grows base H
  have bound := Nat.mul_le_mul (Nat.sub_le b 1) (Nat.le_of_lt high)
  have size := Nat.mul_le_mul_right (b^H) (Nat.sub_le b 4)
  have room := Nat.mul_le_mul_right (b^H) (show 1 ≤ b by omega)
  have tail := digits_le_value base w
  have slack := Nat.mul_le_mul_right (b*b^H) hb
  unfold offset Scale.level
  unfold pivotHeight at top
  rw [Nat.pow_succ' (n:=H+1),Nat.pow_succ' (n:=H)]
  omega

end Classification.General.Physical.Pre

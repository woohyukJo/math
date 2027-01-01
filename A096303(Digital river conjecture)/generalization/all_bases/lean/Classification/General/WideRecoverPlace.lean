import Classification.General.WideRecoverSize
import Classification.General.ShiftedPortion

/-!
Position of a failed tracking step in DigitWitness §3. If the
clock were already past the pivot, its low part would have at
most three digits, too few to cause a loss of b². -/
namespace Classification.General.WideRecover

variable {b k Y t : Nat} {x U x' U' A : Int}

theorem place (hb : 128 ≤ b) (cost : -(↑(b/4 : Nat):Int) ≤ A)
    (high : b+4 ≤ k) (_pos : 0 < Y) (align : b^k ∣ Y)
    (above : (Y:Int) ≤ x) (small : x < (Y:Int)+↑(b^k : Nat))
    (before : U < (Y:Int)) (left : U+↑(22*b : Nat) ≤ (t:Int)+↑(b^2 : Nat))
    (right : (t:Int)-↑(9*b^2 : Nat) ≤ U) (jump : U' ≤ U+↑(3*b : Nat))
    (step : x' = Chart.positive b A t x.toNat)
    (lost : U' > x'+↑(b^2 : Nat))
    (near : (Y:Int) ≤ U+↑((b-1)*k : Nat)-↑(b^2 : Nat)) :
    t < Y ∧ Y ≤ t+(b-1)*k ∧ x' < (Y:Int) := by
  have base : 2 ≤ b := by omega
  have space : 7*b ≤ b^2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨?_,by omega,by omega⟩
  apply Nat.lt_of_not_ge
  intro late
  have three : 9*b^2 ≤ b^3 := by
    rw [Nat.pow_succ' (n:=2)]
    exact Nat.mul_le_mul_right _ (by omega)
  have short : t-Y < b^3 := by omega
  have window := Nat.pow_le_pow_right (by omega : 0 < b) (by omega : 3 ≤ k)
  have clock := Matched.digits_remove base align late (by omega)
  have digits := digits_power_bound base short
  have state := Matched.digits_remove base align (by omega : Y ≤ x.toNat) (by omega)
  rw [Chart.positive] at step
  omega

end Classification.General.WideRecover

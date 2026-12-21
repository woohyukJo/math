import Classification.Six.One.Data
import Classification.Six.Cell.Weight

namespace Classification.Six.One
open Cell
open Octal.Grid (span)
open Octal.Cell (total)

private def cut := (6^5+1)*6^4
private def cap := (den*radixSum^5+den^6)*radixSum^4

private theorem prefixBound : total (wt 10) cut≤cap := by
  unfold cut cap
  rw [weightScale (n:=6) 4 (by decide)]
  apply Nat.mul_le_mul_right
  rw [total,shortTotal 1 5,Nat.pow_one]
  have := most (x:=6^5) (k:=6) (by decide)
  omega

private theorem compare {n a b : Nat}
    (test : 1000*(10004*a*cap)+target*b*(1000*den^10) <
      target*b*(994*(den^4*radixSum^6))) :
    10004*a*total (wt (10+n)) (cut*6^n) <
      target*b*span (mass (10+n)) (6^n) (6^(6+n)) := by
  have clock : total (wt (10+n)) (cut*6^n)≤cap*radixSum^n := by
    rw [weightScale n (by decide)]
    exact Nat.mul_le_mul_right _ prefixBound
  have lost : total (mass (10+n)) (6^n)≤den^10*radixSum^n := by
    rw [← shortTotal]
    apply Octal.Cell.mono
    intro i _
    unfold mass
    split <;> omega
  have scale := Nat.mul_lt_mul_of_pos_right test
    (show 0<radixSum^n from Nat.pow_pos (by decide))
  rw [Nat.add_mul] at scale
  simp only [Nat.mul_assoc _ _ (radixSum^n),← Nat.pow_add] at scale
  have upper := Nat.mul_le_mul_left (target*b) (Nat.mul_le_mul_left 1000 lost)
  have lower := Nat.mul_le_mul_left (target*b) (goodBound (by omega : 4≤6+n) 4)
  rw [show 4+(6+n)=10+n by omega,Nat.mul_left_comm (target*b) 1000] at lower
  rw [Nat.mul_left_comm (target*b) 1000 (total _ _)] at upper
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ clock)
  rw [span,Nat.mul_sub]
  omega

/-- The weight up to one sixth plus one word of relative length
    6^(-6) cannot pay for all the intervening good cells. -/
theorem budget {h : Nat} (hh : 10≤h) :
    10004*4^(4-3)*total (wt h) (6^(h-1)+6^(h-6)) <
    target*5^(4-3)*span (mass h) (6^(h-10)) (6^(h-4)) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hh
  have eq : 6^(10+n-1)+6^(10+n-6)=cut*6^n := by
    rw [show 10+n-1=9+n by omega,show 10+n-6=4+n by omega,
      Nat.pow_add,Nat.pow_add,← Nat.add_mul]
    rfl
  rw [eq,show 10+n-10=n by omega,show 10+n-4=6+n by omega]
  exact compare (by decide +kernel)

end Classification.Six.One

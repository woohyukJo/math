import Classification.Seven.Cell.Weight

namespace Classification.Seven.Cell
open Octal.Grid
open Octal.Cell (total)

private theorem fullMass {k : Nat} (hk : 3≤k) :
    994*(den^4*radixSum^k)≤1000*total (mass (4+k)) (7^k) := by
  by_cases large : 4≤k
  · exact goodBound large 4
  rw [← shortTotal]
  have take : total (wt (4+k)) (7^k)≤total (mass (4+k)) (7^k) := by
    apply Octal.Cell.mono
    intro x lt
    have g : Good x := by
      intro v hv
      rw [show k=3 by omega] at lt
      have : R.s v≤42 := R.lowDigits 7 v (by change v<7^7;omega)
      omega
    rw [goodMass g];omega
  omega

/-- Split off the four clock digits and charge the omitted initial
    interval at its full weight. Both costs scale by the same power
    of the digit weight sum as the lower bound for the good cells. -/
private theorem budgetCore {k a b : Nat} (hk : 3≤k)
    (test : 1000*(10004*a*(quick 4 350*radixSum^3))+goal*b*(1000*den^7) <
      goal*b*(994*(den^4*radixSum^3))) :
    10004*a*total (wt (4+k)) (50*7^(k+1)) <
      goal*b*span (mass (4+k)) (7^(k-3)) (7^k) := by
  have clock : total (wt (4+k)) (50*7^(k+1))=quick 4 350*radixSum^k := by
    rw [Nat.pow_succ',← Nat.mul_assoc,weightScale k (by decide),quickCorrect (by decide)]
  have lost : total (mass (4+k)) (7^(k-3))≤den^7*radixSum^(k-3) := by
    rw [← shortTotal,show 7+(k-3)=4+k by omega]
    apply Octal.Cell.mono
    intro i _
    unfold mass
    split <;> omega
  have scale := Nat.mul_lt_mul_of_pos_right test
    (show 0<radixSum^(k-3) from Nat.pow_pos (by decide))
  rw [Nat.add_mul] at scale
  simp only [Nat.mul_assoc _ _ (radixSum^(k-3)),← Nat.pow_add,
    Nat.add_sub_of_le (show 3≤k by omega)] at scale
  have upper := Nat.mul_le_mul_left (goal*b) (Nat.mul_le_mul_left 1000 lost)
  have lower := Nat.mul_le_mul_left (goal*b) (fullMass hk)
  rw [Nat.mul_left_comm (goal*b) 1000] at lower
  rw [Nat.mul_left_comm (goal*b) 1000 (total _ _)] at upper
  rw [clock,span,Nat.mul_sub]
  omega

theorem budget {k : Nat} (hk : 3≤k) :
    10004*7^(3-1)*total (wt (4+k)) (50*7^(k+1)) <
      goal*8^(3-1)*span (mass (4+k)) (7^(k-3)) (7^k) :=
  budgetCore hk (by decide +kernel)

end Classification.Seven.Cell

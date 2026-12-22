import Classification.Six.Cell.Delay

namespace Classification.Six.Cell
open Octal.Grid
open Octal.Cell (total extendTotal)

private def cut := (6^5+2)*6^4
private def cap := (den*radixSum^5+2*den^6)*radixSum^4

private theorem prefixBound : total (wt 10) cut≤cap := by
  unfold cut cap
  rw [weightScale (n:=6) 4 (by decide)]
  apply Nat.mul_le_mul_right
  rw [total,total,shortTotal 1 5,Nat.pow_one]
  have := most (x:=6^5) (k:=6) (by decide)
  have := most (x:=6^5+1) (k:=6) (by decide)
  omega

private theorem compare {n a b : Nat}
    (test : 1000*(10004*a*cap)+goal*b*(1000*den^10) <
      goal*b*(994*(den^4*radixSum^6))) :
    10004*a*total (wt (10+n)) (cut*6^n) <
      goal*b*span (mass (10+n)) (6^n) (6^(6+n)) := by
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
  have upper := Nat.mul_le_mul_left (goal*b) (Nat.mul_le_mul_left 1000 lost)
  have lower := Nat.mul_le_mul_left (goal*b) (goodBound (by omega : 4≤6+n) 4)
  rw [show 4+(6+n)=10+n by omega,Nat.mul_left_comm (goal*b) 1000] at lower
  rw [Nat.mul_left_comm (goal*b) 1000 (total _ _)] at upper
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ clock)
  rw [span,Nat.mul_sub]
  omega

/-- The same table works at two lower coefficients up to the first
    sixth plus two words of relative length 6^(-6). -/
theorem window {h c i j x y : Nat} (hh : 10≤h) (hc : c=2 ∨ c=3)
    (small : x<6^(h-6)) (time : j≤6^(h-1)+2*6^(h-6))
    (tag : Tagged 2 c 0 i x) (path : Track c 0 i x j y) :
    y<6^h := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hh
  have budget : 10004*4^(4-c)*total (wt (10+n)) (cut*6^n) <
      goal*5^(4-c)*span (mass (10+n)) (6^n) (6^(6+n)) := by
    rcases hc with rfl|rfl <;> exact compare (by decide +kernel)
  have size : 6^(6+n)≤6^(10+n) := R.pow_mono (by omega : 6+n≤10+n)
  have big : 1296*6^(6+n)=6^(10+n) := by
    change 6^4*_=_
    rw [← Nat.pow_add,show 4+(6+n)=10+n by omega]
  rw [show 10+n-6=4+n by omega,Nat.pow_add] at small
  rw [show 10+n-6=4+n by omega,show 10+n-1=9+n by omega,Nat.pow_add,Nat.pow_add] at time
  have clock : j≤cut*6^n := by unfold cut;omega
  have lim : j≤6^(10+n) := by rw [Nat.pow_add];omega
  by_cases top : 6^(10+n)≤y
  · have g := passage certified (by omega : c≤4) size
      (show x<1296*6^n from small) lim (by rw [big];exact top : 1296*6^(6+n)≤y) tag path
    have cost := Nat.le_trans (spanTotal (wt (10+n)) i j) (extendTotal _ clock)
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans g (Nat.mul_le_mul_left _ cost)) budget)
  omega

end Classification.Six.Cell

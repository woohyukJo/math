import Classification.OctalCellGood
namespace Classification.Octal.Cell

def margin (k : Nat) := den^k*(2*k-5)

theorem baseMass : radixSum^4≤total (mass 4) (8^4) := by
  rw [← whole 4]
  apply Cell.mono
  intro x lt
  have g : Good x := by
    intro z hz
    have : O.s z≤56 := O.lowDigits 8 z (by change z<8^8;omega)
    omega
  rw [goodMass g];omega

theorem marginStep {k : Nat} (hk : 4≤k) :
    margin (k+1)+radixSum*loss k≤radixSum*margin k := by
  unfold margin loss
  rw [Nat.pow_succ, Nat.mul_assoc (den^k),Nat.mul_left_comm radixSum,
    Nat.mul_left_comm radixSum]
  rw [← Nat.mul_add]
  apply Nat.mul_le_mul_left
  change 279936*(2*(k+1)-5)+1288991*(k-3)≤1288991*(2*k-5)
  omega

theorem initialStep {k : Nat} (eq : k=4) :
    99*radixSum^k+100*margin k≤100*total (mass k) (8^k) := by
  rw [eq]
  have numeric : 99*radixSum^4+100*margin 4≤100*radixSum^4 := by decide +kernel
  exact Nat.le_trans numeric (Nat.mul_le_mul_left 100 baseMass)

theorem lower {k : Nat} (hk : 4≤k) :
    99*radixSum^k+100*margin k≤100*total (mass k) (8^k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : k=3
    · exact initialStep (by omega : k.succ=4)
    have h := Nat.mul_le_mul_left radixSum (ih (by omega))
    rw [Nat.mul_add,Nat.mul_left_comm radixSum 99,Nat.mul_left_comm radixSum 100,
      Nat.mul_left_comm radixSum 100 (total _ _)] at h
    have := marginStep (by omega : 4≤k)
    have := copies k
    rw [show radixSum^k.succ=radixSum*radixSum^k from Nat.pow_succ']
    omega

theorem goodBound {k : Nat} (hk : 4≤k) (n : Nat) :
    99*(den^n*radixSum^k)≤100*total (mass (n+k)) (8^k) := by
  have b := Nat.le_trans (Nat.le_add_right _ _) (lower hk)
  have g := Nat.mul_le_mul_left (den^n) b
  rw [goodTotal,Nat.mul_left_comm 99,Nat.mul_left_comm 100]
  exact g

end Classification.Octal.Cell

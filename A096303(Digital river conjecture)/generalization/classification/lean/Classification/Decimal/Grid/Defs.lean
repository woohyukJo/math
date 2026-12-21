import Classification.Decimal.Gate.Wide

namespace Classification.Decimal.Grid
open Cell

def space (k X : Nat) := X*10^(k+4)
def time (k T : Nat) := T*10^(k+3)
def slack (k : Nat) := 10^(k-9)

def pad (k c : Nat) := 10^(k-(4*c+1))

def budget (c X T Y Z : Nat) :=
  10004*7^(5-c)*((quick 5 Z-quick 5 T)*radixSum^12+den^17) <
    (2108*998*8^(5-c))*radixSum^9*(den^3*(quick 5 Y-quick 5 X))

theorem timeLimit {k Z : Nat} (_hk : 64≤k) (u : Z<10^5) :
    time k Z+slack k≤10^(8+k) := by
  have h := Nat.mul_le_mul_right (10^(k+3)) u
  rw [Nat.succ_mul,← Nat.pow_add,show 5+(k+3)=8+k by omega] at h
  have : 10^(k-9)≤10^(k+3) := D.pow_mono (by omega : k-9≤k+3)
  unfold time slack;omega

end Classification.Decimal.Grid

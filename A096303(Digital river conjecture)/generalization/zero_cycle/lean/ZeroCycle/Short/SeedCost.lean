import ZeroCycle.Short.Signed
namespace ZeroCycle.Short.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

def M := b^2
def B := b^3

theorem square : R.M = D*D + 2*D+1 := by
  unfold M
  rw [Nat.pow_two,R.base]
  shortArith

theorem squareLarge : 7*D+1 ≤ R.M := by
  have := Nat.mul_le_mul_left D R.low
  rw [R.square]
  omega


def H := 28*D
def floor := R.H
def p₀ := if D=5 then 6 else 9
def cutoff := if D=5 then 40 else R.M+2*b
def Δ := if D=5 then 930 else (D*(R.p₀-1)+1)*(R.M+2*b)
def P := b^R.p₀

theorem Bmul : R.B = b*R.M := by rw [B,M,Nat.pow_succ,Nat.mul_comm]
theorem Blarge : 6*R.M ≤ R.B := by rw [R.Bmul];exact Nat.mul_le_mul_right _ R.large
theorem Lmul : b^4 = b*R.B := by rw [B,Nat.pow_succ,Nat.mul_comm]
theorem Llarge : 6*R.B ≤ b^4 := by rw [R.Lmul];exact Nat.mul_le_mul_right _ R.large
theorem Bphase : R.EqD R.B 1 := R.powPhase 3
theorem Mphase : R.EqD R.M 1 := R.powPhase 2
theorem bphase : R.EqD b 1 := by simpa using R.powPhase 1
theorem Hbounds : D*28≤R.H ∧ R.H+2*D<R.B := by
  have := R.Blarge
  have := R.squareLarge
  unfold H;omega
end ZeroCycle.Short.Radix

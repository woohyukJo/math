import ZeroCycle.Short.Copy
namespace ZeroCycle.Short.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

def nextScale (k : Nat) := (b^k-1)/D
def k₁ := R.nextScale R.k₀
def k₂ := R.nextScale R.k₁

theorem scaleEq (k : Nat) : D*R.nextScale k+1=b^k := by
  obtain ⟨n,h⟩ := R.congrS (b^k)
  rw [R.powSum] at h
  unfold nextScale
  rw [h,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ R.dPos,Nat.add_comm]

theorem scaleGrowth (k : Nat) (h : 1≤k) : b^(k-1) ≤ R.nextScale k := by
  have e := R.prefixPower (k-1)
  rw [Nat.sub_add_cancel h] at e
  have a := R.scaleEq k
  have p := R.pow_pos (k-1)
  exact Nat.le_of_mul_le_mul_left (by omega : D*b^(k-1)≤D*R.nextScale k) R.dPos

theorem singleSetup {k V : Nat} (hk : 5≤k) (r : R.Rev 1 (D*k+D) V true)
    (sm : V<b^k) : R.Setup k (b^k) 1 (b^k) (R.param (R.nextScale k)) 0 V := by
  have a := R.scaleGrowth k (by omega)
  have p := R.pow_pos (k-1)
  have t := R.param_eq (by omega : 0<R.nextScale k)
  have s := R.scaleEq k
  exact ⟨hk,rfl,Or.inl rfl,(Nat.one_mul _).symm,by decide,by omega,by omega,
    R.paramPhase (by omega),r,sm⟩

theorem seedSetup :
    R.Setup R.k₀ (b^R.k₀) 1 (b^R.k₀) (R.param R.k₁) 0 (2*R.M+2*D) := by
  have l := R.k₀_bounds
  have p := Nat.mul_le_mul_left D l.2.1
  have := R.squareLarge
  have := R.Blarge
  have g : R.B≤b^R.k₀ := R.pow_mono (by omega : 3≤R.k₀)
  exact R.singleSetup (by omega) (R.revMono R.revOne.1 (by omega) (by omega) (by omega)) (by omega)
end ZeroCycle.Short.Radix

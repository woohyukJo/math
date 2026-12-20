import ZeroCycle.Short.FwdBounds
namespace ZeroCycle.Short.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

theorem lateWeaken {H U N : Nat} (h : R.Late H U N) : R.LateAligned H U N := by
  exact h

theorem delayBound (k p j : Nat) (h : D*(k+1)+1 ≤ b^p)
    (e : p+1+j ≤ k-1) : 2*(D*(k+1)+1)*b^j ≤ b^(k-1) := by
  have a := Nat.mul_le_mul_left 2 h
  have d := R.double (by omega : p < p+1)
  have t := Nat.mul_le_mul_right (b^j) (show 2*(D*(k+1)+1) ≤ b^(p+1) by omega)
  rw [← Nat.pow_add] at t
  exact Nat.le_trans t (R.pow_mono e)

theorem capLate (k : Nat) (hk : 28≤k) :
    ∃ H U J, R.LateAligned H U J ∧ D*(k+1) ≤ H ∧ 2*U ≤ b^k ∧
      2*(D*(k+1)+1)*J ≤ b^(k-1) ∧ J < b^k := by
  by_cases mid : k≤45
  · have z := R.closeCycle R.midFwd (by decide) (by decide : 2*9+1≤19)
    have v := R.lateCycle z 0
    have a : D*(k+1)+1≤b^7 := by
      have l := Nat.mul_le_mul_left D (by omega : k+1≤46)
      have := R.pow_mono (by decide : 4≤7)
      have := R.Llarge
      have := R.Blarge
      have := R.squareLarge
      omega
    exact ⟨_,_,_,v,by omega,Nat.le_of_lt (R.double (by omega)),R.delayBound k 7 19 a (by omega),
      R.powStrict (by omega)⟩
  let p := 4+(k-46)/16
  have l := R.linearGrowth (p-1) (by unfold p;omega)
  have a : D*(k+1)+1 ≤ b^p := by
    have e := Nat.mul_le_mul_left D (by unfold p at *;omega : k+2 ≤ b^(p-1))
    rw [show k+2=k+1+1 by omega,Nat.mul_succ] at e
    have t := Nat.mul_le_mul_right (b^(p-1)) (by have := R.base;omega : D≤b)
    rw [Nat.mul_comm b (b^(p-1)),← Nat.pow_succ,show (p-1).succ=p by unfold p;omega] at t
    have := R.low
    omega
  exact ⟨_,_,_,R.lateWeaken (R.latePower p (by unfold p;omega)),by omega,
    Nat.le_of_lt (R.double (by unfold p;omega)),R.delayBound _ _ _ a (by unfold p;omega),
    R.powStrict (by unfold p;omega)⟩

end ZeroCycle.Short.Radix

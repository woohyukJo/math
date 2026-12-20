import PowerFamily.MidCycle
namespace PowerFamily.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

theorem lateWeaken {H U N : Nat} (h : R.Late H U N) : R.LateAligned H U N := by
  obtain ⟨f,hf⟩ := h
  refine ⟨f,fun i hi => ?_⟩
  obtain ⟨p,q,a⟩ := hf i hi
  exact ⟨p,q,fun x hx _ => a _ hx (by intro;contradiction)⟩

theorem delayBound (k p j : Nat) (h : D*(k+1)+1 ≤ b^p)
    (e : p+1+j ≤ k-1) : 2*(D*(k+1)+1)*b^j ≤ b^(k-1) := by
  have a := Nat.mul_le_mul_left 2 h
  have d := R.double (by omega : p < p+1)
  have t := Nat.mul_le_mul_right (b^j) (show 2*(D*(k+1)+1) ≤ b^(p+1) by omega)
  rw [← Nat.pow_add] at t
  exact Nat.le_trans t (R.pow_mono e)

theorem lowBudget (k : Nat) (l : k≤29) : D*(k+1)+1 ≤ b^3 := by
  have a := Nat.mul_le_mul_left D (by omega : k+1≤30)
  have := R.squareLarge
  have := R.Blarge
  change _ ≤ R.B
  omega

theorem tightDelay (k j : Nat) (l : k ≤ 29) (u : j+4≤k) :
    2*(D*(k+1)+1)*b^j ≤ b^(k-1) := by
  have a := Nat.mul_le_mul_left D (by omega : k+1≤30)
  have t := R.squareLarge
  have e := R.Blarge
  have f : 2*(D*(k+1)+1) ≤ b^3 := by change _≤R.B;omega
  have z := Nat.mul_le_mul_right (b^j) f
  rw [← Nat.pow_add] at z
  exact Nat.le_trans z (R.pow_mono (by omega))

theorem capLate (k : Nat) (hk : 8≤k) :
    ∃ H U J, R.LateAligned H U J ∧ D*(k+1) ≤ H ∧ 2*U ≤ b^k ∧
      2*(D*(k+1)+1)*J ≤ b^(k-1) ∧ J < b^k := by
  by_cases small : k≤15
  · have h := Nat.mul_le_mul_left D (by omega : k+1≤16)
    have w : R.LateAligned R.H (2*R.B) (b^4) := R.Hlate
    have := R.Hbounds
    have := R.Llarge
    have := R.pow_mono (by omega : 4≤k)
    exact ⟨_,_,_,w,by omega,by omega,R.tightDelay _ _ (by omega) (by omega),
      R.powStrict (by omega)⟩
  by_cases mid : k≤29
  · have w := R.double (by omega : 7<k)
    have e := R.double (by decide : 6<7)
    have g : 2*R.B<b^6 := R.double (by decide : 3<6)
    exact ⟨_,_,_,R.lateWeaken R.midLate,by have := R.lowBudget k mid;omega,
      by omega,R.tightDelay _ _ mid (by omega),R.powStrict (by omega)⟩
  let p := 3+(k-30)/16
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

end PowerFamily.Radix

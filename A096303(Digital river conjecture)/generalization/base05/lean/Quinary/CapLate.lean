import Quinary.Forward
namespace Quinary

theorem capLate (k : Nat) (hk : 5 ≤ k) :
    ∃ H U J, Late H U J ∧ 4*k+4 ≤ H ∧ 2*U ≤ 5^k ∧
      10*((4*k+5)*J) ≤ (if k=5 then 10*5^k else 5^k) ∧ J < 5^k := by
  by_cases b : k=5
  · subst k
    exact ⟨_,_,_,late32,by decide,by decide,by decide,by decide⟩
  rw [if_neg b]
  by_cases t : k=6
  · subst k
    exact ⟨_,_,_,late32,by decide,by decide,by decide,by decide⟩
  by_cases s : k ≤ 19
  · have l : 10*((4*k+5)*125) ≤ 5^k := by
      have h7 : 7 ≤ k := by omega
      clear hk s t b
      induction h7 with
      | refl => decide
      | step _ ih => rw [Nat.pow_succ]; omega
    have p : 5^7 ≤ 5^k := Nat.pow_le_pow_right (by decide) (by omega)
    exact ⟨_,_,_,late80,by omega,by omega,l,by omega⟩
  by_cases m : k ≤ 30
  · have p : 5^20 ≤ 5^k := Nat.pow_le_pow_right (by decide) (by omega)
    have h := lateCycle (p := 15) (closeCycle smallFwd (by decide) (by decide)) 0
    exact ⟨_,_,_,h,by omega,by omega,by omega,by omega⟩
  obtain ⟨a,h,c⟩ := exponent (4*k+4) (by omega)
  let p := a+1
  have hp : 4 ≤ p := by
    by_cases hx : p ≤ 3
    · have r : 5^(a+1) ≤ 5^3 := Nat.pow_le_pow_right (by decide) hx
      omega
    omega
  have d : 7*p+3 ≤ k := by
    unfold p
    by_cases hx : a ≤ 3
    · omega
    have := lin40 a (by omega)
    omega
  have v : 5^(3*p+1) ≤ 5^k := Nat.pow_le_pow_right (by decide) (by omega)
  have u : 5^((p+2)+(6*p+1)) ≤ 5^k := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_succ] at v
  rw [Nat.pow_add] at u
  have r : 10*(4*k+5) ≤ 5^(p+2) := by
    rw [Nat.pow_add]
    change 4*k+4 < 5^p at c
    omega
  have l := Nat.mul_le_mul_right (5^(6*p+1)) r
  rw [Nat.mul_assoc] at l
  have w : 5^(6*p+1+1) ≤ 5^k := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_succ] at w
  have := grows (6*p+1)
  exact ⟨_,_,_,latePower p hp,Nat.le_of_lt c,by omega,by omega,by omega⟩

end Quinary

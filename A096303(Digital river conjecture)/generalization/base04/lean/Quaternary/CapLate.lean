import Quaternary.Forward
namespace Quaternary

theorem capLate (k : Nat) (hk : 6 ≤ k) :
    ∃ H U J, Late H U J ∧ 3*k+3 ≤ H ∧ 2*U ≤ 4^k ∧
      8*((3*k+4)*J) ≤ (if k=6 then 8*4^k else 4^k) ∧ J < 4^k := by
  by_cases b : k=6
  · subst k
    exact ⟨_,_,_,late40,by decide,by decide,by decide,by decide⟩
  rw [if_neg b]
  by_cases s : k ≤ 12
  · have l : 8*((3*k+4)*64) ≤ 4^k := by
      have h7 : 7 ≤ k := by omega
      clear hk s b
      induction h7 with
      | refl => decide
      | step _ ih => rw [Nat.pow_succ]; omega
    have p : 4^7 ≤ 4^k := Nat.pow_le_pow_right (by decide) (by omega)
    exact ⟨_,_,_,late40,by omega,by omega,l,by omega⟩
  by_cases m : k ≤ 30
  · have p : 4^13 ≤ 4^k := Nat.pow_le_pow_right (by decide) (by omega)
    exact ⟨_,_,_,late96,by omega,by omega,by omega,by omega⟩
  obtain ⟨a,h,c⟩ := exponent (3*k+3) (by omega)
  let p := a+1
  have hp : 4 ≤ p := by
    by_cases hx : p ≤ 3
    · have r : 4^(a+1) ≤ 4^3 := Nat.pow_le_pow_right (by decide) hx
      omega
    omega
  have d : 7*p+3 ≤ k := by
    unfold p
    by_cases hx : a ≤ 3
    · omega
    have := lin40 a (by omega)
    omega
  have v : 4^(3*p+1) ≤ 4^k := Nat.pow_le_pow_right (by decide) (by omega)
  have u : 4^((p+2)+(6*p+1)) ≤ 4^k := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_succ] at v
  rw [Nat.pow_add] at u
  have r : 8*(3*k+4) ≤ 4^(p+2) := by
    rw [Nat.pow_add]
    change 3*k+3 < 4^p at c
    omega
  have l := Nat.mul_le_mul_right (4^(6*p+1)) r
  rw [Nat.mul_assoc] at l
  have w : 4^(6*p+1+1) ≤ 4^k := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_succ] at w
  have := grows (6*p+1)
  exact ⟨_,_,_,latePower p hp,Nat.le_of_lt c,by omega,by omega,by omega⟩

end Quaternary

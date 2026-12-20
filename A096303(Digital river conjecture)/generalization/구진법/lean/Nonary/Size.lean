import Nonary.Window
namespace Nonary

structure Size (k H U J : Nat) : Prop where
  floor : 32*k ≤ H
  peak : U ≤ (288*k)^3
  delay : 512*(8*k+9)*(J+302) < 9^(k-1)
  late : Late H U J
  forward : Fwd H U
  small : 512*(U+1) < 9^(k-1)
  period : ∃ p, U=9^p ∧ 2*p+1 ≤ k-1

theorem sizes (k : Nat) (hk : 800 ≤ k) : ∃ H U J, Size k H U J := by
  obtain ⟨m,b,c⟩ := exponent (32*k) (by omega)
  let p := m+1
  have hp : 4 ≤ p := by
    by_cases h : p ≤ 3
    · have r : 9^(m+1) ≤ 9^3 := Nat.pow_le_pow_right (by decide) h
      omega
    omega
  have t : 7*p+12 ≤ k := by
    by_cases h : m < 7
    · unfold p
      omega
    have := linear80 m (by omega)
    unfold p
    omega
  have hp' : 9^p ≤ 288*k := by unfold p; rw [Nat.pow_succ]; omega
  refine ⟨9^p,9^(3*p),9^(6*p+1),Nat.le_of_lt c,?_,?_,latePower p (by omega),
    forward p (by omega),?_,⟨3*p, rfl, by omega⟩⟩
  · rw [Nat.mul_comm,Nat.pow_mul]
    exact Nat.pow_le_pow_left hp' 3
  · have e : 9^((p+4)+(6*p+5)) < 9^(k-1) := powStrict (by omega)
    rw [Nat.pow_add] at e
    have l : 512*(8*k+9) ≤ 9^(p+4) := by
      rw [Nat.pow_add]
      change 32*k < 9^p at c
      omega
    have u : 9^(6*p+1)+302 ≤ 9^(6*p+5) := by
      rw [show 6*p+5=6*p+1+4 by omega,Nat.pow_add 9 (6*p+1) 4]
      have := grows (6*p+1)
      omega
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul l u) e
  · have e : 9^(3*p+4) < 9^(k-1) := powStrict (by omega)
    rw [Nat.pow_add] at e
    have := grows (3*p)
    omega

end Nonary

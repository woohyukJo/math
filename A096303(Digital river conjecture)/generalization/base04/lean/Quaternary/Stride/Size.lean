import Quaternary.Stride.Power
import Quaternary.Stride.Special
import Quaternary.Window
namespace Quaternary.Stride

structure Size (k H U J : Nat) : Prop where
  floor : 12*k ≤ H
  peak : U ≤ (48*k)^3
  delay : 128*(3*k+4)*(J+302) < 4^(k-1)
  late : Late H U J
  forward : Fwd H U
  small : 128*(U+1) < 4^(k-1)
  tail : ∃ V, Fwd U V ∧ 8*k+8 ≤ U ∧ U ≤ V ∧ V+1 ≤ W (3*k-1) ∧ V+1 < 4^k
  period : ∃ p, U=4^p ∧ 6*p+3 ≤ k-1 ∧ 4≤p ∧ 3*p+1≤2*(3*k-1)/27

theorem sizes (k : Nat) (hk : 250 ≤ k) : ∃ H U J, Size k H U J := by
  obtain ⟨m,b,c⟩ := exponent (12*k) (by omega)
  let p := m+1
  have hp : 4 ≤ p := by
    by_cases h : p ≤ 3
    · have r : 4^(m+1) ≤ 4^3 := Nat.pow_le_pow_right (by decide) h
      omega
    omega
  have t : 18*p+12 ≤ k := by
    by_cases h : m < 7
    · unfold p
      omega
    have := linear800 m (by omega)
    unfold p
    omega
  have hp' : 4^p ≤ 48*k := by unfold p; rw [Nat.pow_succ]; omega
  have ax : 3*(3*p)+1 ≤ 2*(3*k-1)/27 := by
    unfold p
    by_cases a : m ≤ 5
    · omega
    by_cases s : m=6
    · subst m;omega
    have := linear800 m (by omega)
    omega
  refine ⟨4^p,4^(3*p),L (6*p+3),Nat.le_of_lt c,?_,?_,latePower p hp,
    forward p hp,?_,?_,⟨3*p, rfl, by omega,by omega,ax⟩⟩
  · rw [Nat.mul_comm,Nat.pow_mul]
    exact Nat.pow_le_pow_left hp' 3
  · have e : 4^((p+4)+(6*p+5)) < 4^(k-1) := powStrict (by omega)
    rw [Nat.pow_add] at e
    have l : 128*(3*k+4) ≤ 4^(p+4) := by
      rw [Nat.pow_add]
      change 12*k < 4^p at c
      omega
    have u : L (6*p+3)+302 ≤ 4^(6*p+5) := by
      rw [show 6*p+5=6*p+3+2 by omega,Nat.pow_add 4 (6*p+3) 2]
      have := grows (6*p+3)
      have := twice (by omega : 1≤6*p+3)
      omega
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul l u) e
  · have e : 4^(3*p+4) < 4^(k-1) := powStrict (by omega)
    rw [Nat.pow_add] at e
    have := grows (3*p)
    omega

  · have l : 4^(3*(3*p)) < W (3*k-1) := powStrict ax
    have t : W (3*k-1) < 4^k := powStrict (by omega)
    have g : 4^p ≤ 4^(3*p) := powMono (by omega)
    exact ⟨_,forward (3*p) (by omega),by unfold p at *;omega,powMono (by omega),by omega,by omega⟩

end Quaternary.Stride

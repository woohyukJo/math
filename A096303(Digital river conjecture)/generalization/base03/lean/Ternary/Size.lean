import Ternary.Track
namespace Ternary

structure Size (k H U J : Nat) : Prop where
  floor : 6*k ≤ H
  peak : U ≤ (18*k)^3
  delay : 32*(2*k+3)*(J+2) < 3^(k-1)
  late : Late H U J
  forward : Fwd H U
  small : 32*(U+1) < 3^(k-1)
  period : ∃ p, U=3^p ∧ 2*p+2 ≤ k-1

theorem sizes (k : Nat) (hk : 1094 ≤ k) : ∃ H U J, Size k H U J := by
  obtain ⟨m,b,c⟩ := exponent (6*k) (by omega)
  let p := m+1
  have hp : 4 ≤ p := by
    by_cases h : p ≤ 3
    · have r : 3^(m+1) ≤ 3^3 := Nat.pow_le_pow_right (by decide) h
      omega
    omega
  have t : 7*p+10 ≤ k := by
    by_cases h : m < 7
    · unfold p
      omega
    have := linear80 m (by omega)
    unfold p
    omega
  have hp' : 3^p ≤ 18*k := by unfold p; rw [Nat.pow_succ]; omega
  refine ⟨3^p,3^(3*p),3^(6*p+2),Nat.le_of_lt c,?_,?_,latePower p hp,
    forward p hp,?_,⟨3*p, rfl, by omega⟩⟩
  · rw [Nat.mul_comm,Nat.pow_mul]
    exact Nat.pow_le_pow_left hp' 3
  · have e : 3^((p+4)+(6*p+3)) < 3^(k-1) := powStrict (by omega)
    rw [Nat.pow_add] at e
    have l : 32*(2*k+3) ≤ 3^(p+4) := by
      rw [Nat.pow_add]
      change 6*k < 3^p at c
      omega
    have u : 3^(6*p+2)+2 ≤ 3^(6*p+3) := by
      rw [Nat.pow_succ 3 (6*p+2)]
      have := grows (6*p+2)
      omega
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul l u) e
  · have e : 3^(3*p+4) < 3^(k-1) := powStrict (by omega)
    rw [Nat.pow_add] at e
    have := grows (3*p)
    omega

theorem afterExit {k M H U J : Nat} {v : Nat → Int} (h : Track k M v)
    (sze : Size k H U J) (i : Nat) (hi : J ≤ i) (hb : i ≤ M) (hv : (M:Int) ≤ v i) :
    v M = M ∨ v M ≤ U := by
  by_cases l : i = M
  · subst i; have := h.last; omega
  obtain ⟨f,hf⟩ := sze.late
  have flo := sze.floor
  have prop (j : Nat) (hj : i+1 ≤ j) (hu : j ≤ M) : v j ≤ f j := by
    induction hj with
    | refl =>
      have := h.reset i (by omega) hv
      have := (hf (i+1) (by omega)).1
      omega
    | @step j hj ih =>
      change i+1 ≤ j at hj
      have b := ih (by omega)
      have c := hf (j+1) (by omega)
      change v (j+1) ≤ f (j+1)
      by_cases n : v j < 0
      · have := h.above j hu n
        omega
      by_cases a : (M:Int) ≤ v j
      · have := h.reset j hu a
        omega
      have d := h.diag j (by omega) hu (by omega) (by omega)
      have e := (hf j (by omega)).2.2 (v j).toNat (by omega)
      omega
  have := prop M (by omega) (by omega)
  have := (hf M (by omega)).2.1
  omega

end Ternary

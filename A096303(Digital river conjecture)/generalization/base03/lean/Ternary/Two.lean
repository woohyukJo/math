import Ternary.Size
namespace Ternary

theorem firstExit {k M : Nat} {v : Nat → Int} (hk : 1094 ≤ k) (hm : M=2*3^k)
    (h : Track k M v) : v M = M ∨ 8*v M ≤ 7*(M:Int) := by
  obtain ⟨H,U,J,sze⟩ := sizes k hk
  have p : 3^(k-1) ≤ 3^k := Nat.pow_le_pow_right (by decide) (by omega)
  by_cases l : ∃ i, 3^k ≤ i ∧ i ≤ M ∧ (M:Int) ≤ v i
  · obtain ⟨i,a,b,c⟩ := l
    have d := sze.delay
    have t := Nat.mul_le_mul_right (J+2) (by omega : 1 ≤ 32*(2*k+3))
    have := afterExit h sze i (by omega) b c
    have := sze.small
    omega
  apply Or.inr
  apply lagEnd (by omega) hm h.diag
  · intro i hi n
    have := h.above i hi n
    omega
  intro i a b
  by_cases e : (M:Int) ≤ v i
  · exact (l ⟨i,a,b,e⟩).elim
  omega

theorem checkpoint {k M : Nat} {v : Nat → Int} (hk : 1094 ≤ k) (hm : M=2*3^k)
    (h : Track k M v) (init : v 0 = M ∨ 8*v 0 ≤ 7*(M:Int)) :
    ∃ i ≤ M, (i:Int) ≤ v i ∧ 8*v i ≤ 7*(M:Int) := by
  have p := linear k (by omega)
  by_cases l : v 0 = M
  · have := h.reset 0 (by omega) (by omega)
    rw [show 0+1=1 by rfl] at this
    exact ⟨1,by omega,by omega,by omega⟩
  by_cases a : 0 ≤ v 0
  · exact ⟨0,by omega,by omega,by omega⟩
  have b := h.above 0 (by omega) (by omega)
  rw [s_zero,show 0+1=1 by rfl] at b
  have par := parity (-1-v 0).toNat
  by_cases c : 0 ≤ v 1
  · exact ⟨1,by omega,by omega,by omega⟩
  have d := h.above 1 (by omega) (by omega)
  rw [small 1 (by decide),show 1+1=2 by rfl] at d
  have r := linear80 (k/8) (by omega)
  have m := h.lower 0 (by omega)
  have u := s_le_of_lt_pow (k/8) (-1-v 0).toNat (by omega)
  unfold F at b
  have w := s_le_of_lt_pow (k/8) (-1-v 1).toNat (by omega)
  unfold F at d
  exact ⟨2,by omega,by omega,by omega⟩

theorem secondExit {k M : Nat} {v : Nat → Int} (hk : 1094 ≤ k) (hm : M=2*3^k)
    (h : Track k M v) (init : v 0 = M ∨ 8*v 0 ≤ 7*(M:Int)) :
    v M = M ∨ v M ≤ ((18*k)^3 : Nat) := by
  obtain ⟨H,U,J,sze⟩ := sizes k hk
  obtain ⟨i,hi,l,u⟩ := checkpoint hk hm h init
  obtain ⟨j,hj,r,e⟩ := forced (v := v) (d := 2) (m := k) hm (by decide)
    (fun t _ => h.diag t (by omega)) hi l
  have grow (t : Nat) (a : i ≤ t) (b : t ≤ M) :
      8*v t ≤ 7*(M:Int) + 8*((2*k+3)*t : Nat) := by
    induction a with
    | refl => omega
    | @step t a ih =>
      have d := ih (by omega)
      have p := linear k (by omega)
      rw [Nat.mul_succ, Nat.succ_eq_add_one]
      by_cases n : v t < 0
      · have := h.above t b n
        omega
      by_cases s : (M:Int) ≤ v t
      · have := h.reset t b s
        omega
      have q := h.diag t (by omega) b (by omega) (by omega)
      have c := s_le_of_lt_pow (k+1) (v t).toNat (by rw [Nat.pow_succ]; omega)
      unfold F at q
      omega
  have late : J ≤ j := by
    by_cases b : j < J
    · have a := grow j hj r
      have t := Nat.mul_le_mul_left (2*k+3) (show j ≤ J+2 by omega)
      have c := sze.delay
      rw [Nat.mul_assoc] at c
      have p : 3^(k-1) ≤ 3^k := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    omega
  have := afterExit h sze j late r e
  have := sze.peak
  omega

end Ternary

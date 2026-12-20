import Quinary.Early
namespace Quinary

theorem afterExit {k M H U J : Nat} {v : Nat → Int} (h : Track k M v)
    (sze : Size k H U J) (i : Nat) (hi : J ≤ i) (hb : i ≤ M) (hv : (M:Int) ≤ v i) :
    v M = M ∨ v M ≤ U := by
  by_cases l : i = M
  · subst i; have := h.last; omega
  obtain ⟨f,hf⟩ := sze.late
  have flo := sze.floor
  have prop (j : Nat) (hj : i+1 ≤ j) (hu : j ≤ M) : f j (v j).toNat := by
    induction hj with
    | refl =>
      have := h.reset i (by omega) hv
      exact (hf (i+1) (by omega)).1 _ (by omega)
    | @step j hj ih =>
      change i+1 ≤ j at hj
      have b := ih (by omega)
      have c := hf (j+1) (by omega)
      change f (j+1) (v (j+1)).toNat
      by_cases n : v j < 0
      · have := h.above j hu n
        exact c.1 _ (by omega)
      by_cases a : (M:Int) ≤ v j
      · have := h.reset j hu a
        exact c.1 _ (by omega)
      have d := h.diag j (by omega) hu (by omega) (by omega)
      rw [show (v (j+1)).toNat=F (v j).toNat+1-(s j+0) by omega]
      exact (hf j (by omega)).2.2 _ b
  have := (hf M (by omega)).2.1 _ (prop M (by omega) (by omega))
  omega

theorem firstExit {k M : Nat} {v : Nat → Int} (hk : 750 ≤ k) (hm : M=4*5^k)
    (h : Track k M v) : v M = M ∨ 40*v M ≤ 39*(M:Int) := by
  obtain ⟨H,U,J,sze⟩ := sizes k hk
  have p : 5^(k-1) ≤ 5^k := Nat.pow_le_pow_right (by decide) (by omega)
  by_cases l : ∃ i, 3*5^k ≤ i ∧ i ≤ M ∧ (M:Int) ≤ v i
  · obtain ⟨i,a,b,c⟩ := l
    have d := sze.delay
    have t := Nat.mul_le_mul_right (J+302) (by omega : 1 ≤ 128*(4*k+5))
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

theorem secondExit {k M : Nat} {v : Nat → Int} (hk : 750 ≤ k) (hm : M=4*5^k)
    (h : Track k M v) (init : v 0 = M ∨ 40*v 0 ≤ 39*(M:Int)) (low : -1-43*(k:Int) ≤ v 0) :
    v M = M ∨ v M ≤ ((80*k)^3 : Nat) := by
  obtain ⟨H,U,J,sze⟩ := sizes k hk
  obtain ⟨i,hi,l,u⟩ := checkpoint hk hm h init low
  obtain ⟨j,hj,r,e⟩ := forced (v := v) (d := 4) (m := k) hm (by decide)
    (fun t _ => h.diag t (by omega)) hi l
  have grow (t : Nat) (a : i ≤ t) (b : t ≤ M) :
      40*v t ≤ 39*(M:Int) + 40*((4*k+5)*t : Nat) := by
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
      have t := Nat.mul_le_mul_left (4*k+5) (show j ≤ J+302 by omega)
      have c := sze.delay
      rw [Nat.mul_assoc] at c
      have p : 5^(k-1) ≤ 5^k := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    omega
  have := afterExit h sze j late r e
  have := sze.peak
  omega

end Quinary

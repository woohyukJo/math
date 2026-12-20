import Nonary.LagEnd
namespace Nonary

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

theorem firstExit {k M : Nat} {v : Nat → Int} (hk : 800 ≤ k) (hm : M=8*9^k)
    (h : Track k M v) : v M = M ∨ 144*v M ≤ 143*(M:Int) := by
  obtain ⟨H,U,J,sze⟩ := sizes k hk
  have p : 9^(k-1) ≤ 9^k := Nat.pow_le_pow_right (by decide) (by omega)
  by_cases l : ∃ i, 7*9^k ≤ i ∧ i ≤ M ∧ (M:Int) ≤ v i
  · obtain ⟨i,a,b,c⟩ := l
    have d := sze.delay
    have t := Nat.mul_le_mul_right (J+302) (by omega : 1 ≤ 512*(8*k+9))
    have := afterExit h sze i (by omega) b c
    have := sze.small
    omega
  apply Or.inr
  apply lagEnd (by omega) hm h.diag h.align
  · intro i hi n
    have := h.above i hi n
    omega
  intro i a b
  by_cases e : (M:Int) ≤ v i
  · exact (l ⟨i,a,b,e⟩).elim
  omega

theorem checkpoint {k M : Nat} {v : Nat → Int} (hk : 800 ≤ k) (hm : M=8*9^k)
    (h : Track k M v) (init : v 0 = M ∨ 144*v 0 ≤ 143*(M:Int)) (low : -1-10*(k:Int) ≤ v 0) :
    ∃ i ≤ M, (i:Int) ≤ v i ∧ 144*v i ≤ 143*(M:Int) := by
  have p := linear k (by omega)
  by_cases l : v 0 = M
  · have u := h.reset 0 (by omega) (by omega)
    exact ⟨0+1,by omega,by omega,by omega⟩
  by_cases a : 0 ≤ v 0
  · exact ⟨0,by omega,by omega,by omega⟩
  have b := h.above 0 (by omega) (by omega)
  rw [s_zero, show 0+1=1 by rfl] at b
  by_cases c : 0 ≤ v 1
  · obtain ⟨x,hx⟩ := h.align 1 (by omega)
    exact ⟨1,by omega,by omega,by omega⟩
  have d := h.above 1 (by omega) (by omega)
  rw [small 1 (by decide),show 1+1=2 by rfl] at d
  have r := linear (k/4) (by omega)
  have u := s_le_of_lt_pow (k/4) (-1-v 0).toNat (by omega)
  unfold F at b
  have w := s_le_of_lt_pow (k/4) (-1-v 1).toNat (by omega)
  unfold F at d
  exact ⟨2,by omega,by omega,by omega⟩

theorem secondExit {k M : Nat} {v : Nat → Int} (hk : 800 ≤ k) (hm : M=8*9^k)
    (h : Track k M v) (init : v 0 = M ∨ 144*v 0 ≤ 143*(M:Int)) (low : -1-10*(k:Int) ≤ v 0) :
    v M = M ∨ v M ≤ ((288*k)^3 : Nat) := by
  obtain ⟨H,U,J,sze⟩ := sizes k hk
  obtain ⟨i,hi,l,u⟩ := checkpoint hk hm h init low
  obtain ⟨j,hj,r,e⟩ := forced (v := v) (d := 8) (m := k) hm (by decide)
    (fun t _ => h.diag t (by omega)) hi (Or.inr (h.align i hi)) l
  have grow (t : Nat) (a : i ≤ t) (b : t ≤ M) :
      144*v t ≤ 143*(M:Int) + 144*((8*k+9)*t : Nat) := by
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
      have t := Nat.mul_le_mul_left (8*k+9) (show j ≤ J+302 by omega)
      have c := sze.delay
      rw [Nat.mul_assoc] at c
      have p : 9^(k-1) ≤ 9^k := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    omega
  have := afterExit h sze j late r e
  have := sze.peak
  omega

theorem bottomExit {k M : Nat} {v : Nat → Int} (hk : k=800) (hm : M=8*9^k)
    (h : Track k M v) : v M = M ∨ v M ≤ ((288*k)^3 : Nat) := by
  by_cases e : v M=M
  · exact .inl e
  have b := h.last
  obtain ⟨w,l,r⟩ := censor hm h.diag h.align (by
    intro i hi c
    rcases c with n|u
    · have := h.above i hi n;omega
    have := h.reset i hi u
    omega) (by omega)
  have t := bounded (by omega) hm l
  rw [r] at t
  apply Or.inr
  apply Int.le_trans t
  rw [hk]
  decide

end Nonary

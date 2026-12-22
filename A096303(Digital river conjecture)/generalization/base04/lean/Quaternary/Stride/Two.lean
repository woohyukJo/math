import Quaternary.Stride.Early
namespace Quaternary.Stride

theorem secondExit {k M H U J : Nat} (sze : Size k H U J) {v : Nat → Int} (hk : 250 ≤ k) (hm : M=3*4^k)
    (h : Active k M v) (init : 96*v 0 ≤ 95*(M:Int)) (low : -1-7*(k:Int) ≤ v 0) :
    v (3*L k) ≤ U := by
  obtain ⟨i,hi,l,u⟩ := checkpoint hk hm h init low
  obtain ⟨j,hj,r,e⟩ := forced (v := v) (d := 3) (m := k) hm (by decide)
    (fun t _ => h.diag t (by omega)) (by omega) hi l (h.phase i (by omega) (by omega))
  have grow (t : Nat) (a : i ≤ t) (b : 2*t+1 < M) :
      96*v t ≤ 95*(M:Int) + 96*((3*k+4)*t : Nat) := by
    induction a with
    | refl => omega
    | @step t a ih =>
      have d := ih (by omega)
      have p := lin40 k (by omega)
      rw [Nat.mul_succ, Nat.succ_eq_add_one]
      by_cases n : v t < 0
      · have := h.above t (by omega) n
        omega
      by_cases s : (M:Int) ≤ v t
      · have := h.reset t (by omega) s
        omega
      have q := h.diag t (by omega) (by omega) (by omega) (by omega)
      have c := s_le_of_lt_pow (k+1) (v t).toNat (by rw [Nat.pow_succ]; omega)
      unfold F at q
      omega
  have late : J ≤ j := by
    by_cases b : j < J
    · have a := grow j hj r
      have t := Nat.mul_le_mul_left (3*k+4) (show j ≤ J+302 by omega)
      have c := sze.delay
      rw [Nat.mul_assoc] at c
      have p : 4^(k-1) ≤ 4^k := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    omega
  have := afterExit h.toTrack sze (by have := twice (by omega : 1≤k);omega : 2*(3*L k)=M) j late (by have := twice (by omega : 1≤k);omega) e
  have := sze.peak
  omega

end Quaternary.Stride

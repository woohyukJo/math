import Ternary.Lag8
import Ternary.CapLate
namespace Ternary

theorem cap {k : Nat} (hk : 8 ≤ k) {y : Nat → Int} (h : Lag k y) :
    10*y (3^k) ≤ 7*((3^k : Nat) : Int) := by
  induction hk generalizing y with
  | refl => have := lag8 h; omega
  | @step k hk ih =>
    change 8 ≤ k at hk
    let N := 3^k
    have hn : 3^(k+1) = 3*N := by rw [Nat.pow_succ]; unfold N; omega
    have a := linear k (by omega)
    change 16*k+10 < N at a
    obtain ⟨H,U,J,⟨f,hf⟩,hh,hu,hj,hl⟩ := capLate k hk
    change 10*U ≤ N at hu
    change J < N at hl
    have init : 10*(y (2*N)-(N:Int)) ≤ 7*(N:Int) := by
      rw [show 2*N=N+N by omega]
      apply ih (y := fun i => y (N+i)-N)
      constructor
      · intro i hi
        have := h.below (N+i) (by change i ≤ N at hi; omega)
        omega
      intro i hi
      change i < N at hi
      have b := h.step (N+i) (by omega)
      have t := h.below (N+i) (by omega)
      have c := translated k i (by change i < 2*N; omega)
      change s (N+i)=1+s i at c

      rw [← Nat.add_assoc]
      by_cases l : (y (N+i)).toNat < N
      · have d := s_le_of_lt_pow k _ l
        unfold F at *
        omega
      let w := (y (N+i)-(N:Int)).toNat
      have d := translated k w (by change w < 2*N; unfold w; omega)
      change s (N+w)=1+s w at d
      rw [show N+w = (y (N+i)).toNat by unfold w; omega] at d
      unfold F at *
      unfold w at d
      omega
    have early (j : Nat) (hj' : j ≤ J) :
        10*y (2*N+j) ≤ 17*(N:Int)+10*((2*k+3)*j : Nat) := by
      induction j with
      | zero => rw [Nat.add_zero,Nat.mul_zero]; omega
      | succ j ih' =>
        have b := h.step (2*N+j) (by omega)
        have c := h.below (2*N+j) (by omega)
        have d := s_le_of_lt_pow (k+1) (y (2*N+j)).toNat (by omega)
        have l := ih' (by omega)
        rw [← Nat.add_assoc,Nat.mul_succ]
        unfold F at b
        omega
    have late (j : Nat) (hj' : J ≤ j) (hj'' : j ≤ N) :
        y (2*N+j) ≤ 2*(N:Int)+f j := by
      induction hj' with
      | refl =>
        have e := early J (by omega)
        rw [Nat.mul_assoc] at hj
        change 10*((2*k+3)*J) ≤ 3*N at hj
        omega
      | @step j hj' ih' =>
        change J ≤ j at hj'
        have t := ih' (by omega)
        have b := h.step (2*N+j) (by omega)
        have c := s_prefix 2 k j hj''
        rw [small 2 (by decide)] at c
        change s (2*N+j) = 2+s j at c
        have l := hf j hj'
        have r := hf (j+1) (by omega)
        change y (2*N+j+1) ≤ 2*(N:Int)+f (j+1)
        by_cases u : (y (2*N+j)).toNat < 2*N
        · have d := s_le_of_lt_pow (k+1) (y (2*N+j)).toNat (by omega)
          unfold F at b
          omega
        let z := (y (2*N+j)).toNat-2*N
        have hz : z ≤ f j := by unfold z; omega
        have d := s_prefix 2 k z (by change z < N; omega)
        rw [small 2 (by decide)] at d
        change s (2*N+z) = 2+s z at d
        rw [show 2*N+z = (y (2*N+j)).toNat by unfold z; omega] at d
        have e := l.2.2 z hz
        unfold F at e b
        unfold z at e d
        omega
    have e := late N (by omega) (by omega)
    have b := (hf N (by omega)).2.1
    rw [hn,show 3*N=2*N+N by omega]
    omega
end Ternary

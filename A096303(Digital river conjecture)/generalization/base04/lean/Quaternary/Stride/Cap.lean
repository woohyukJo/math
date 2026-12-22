import Quaternary.Stride.Lag
namespace Quaternary.Stride

theorem rhoTranslate {k j : Nat} (hj : j<4^k) : rho (4^k+j)=2+rho j := by
  unfold rho
  rw [Nat.mul_add]
  by_cases b : 2*j<4^k
  · rw [s_prefix _ _ _ b,small 2 (by decide)]
  have a := s_prefix 1 k (2*j-4^k) (by omega)
  rw [Nat.one_mul,show 4^k+(2*j-4^k)=2*j by omega,small 1 (by decide)] at a
  have c := s_prefix 3 k (2*j-4^k) (by omega)
  rw [show 3*4^k+(2*j-4^k)=2*4^k+2*j by omega,small 3 (by decide)] at c
  omega

theorem cap {k : Nat} (hk : 6 ≤ k) {y : Nat → Int} (h : Lag k y) :
    8*y (L k) ≤ 5*((4^k : Nat) : Int) := by
  induction hk generalizing y with
  | refl => have := lag6 h; change y 2048 ≤ 21 at this;change 8*y 2048 ≤ _; omega
  | @step k hk ih =>
    change 6 ≤ k at hk
    change Lag (k+1) y at h
    let N := 4^k
    have hn : 4^(k+1)=4*N := by rw [Nat.pow_succ]; unfold N; omega
    have a := lin40 k (by omega)
    change _ ≤ N at a
    obtain ⟨H,U,J,⟨_,f,hf⟩,hh,hu,hj,hl⟩ := capLate k hk
    change 2*U ≤ N at hu
    change J < N at hl
    have tL := twice (by omega : 1≤k)
    change 2*L k=N at tL
    have nL := twice (by omega : 1≤k+1)
    have sub := subLag hk h
    have init : 8*y N+8*((3*k+4)*J : Nat) ≤ 16*(N:Int) := by
      have t := ih sub
      change 8*(y (L k+L k)-(N:Nat)) ≤ 5*(N:Int) at t
      rw [show L k+L k=N by omega] at t
      omega
    have early (j : Nat) (hj' : j ≤ J) :
        8*y (N+j)+8*((3*k+4)*J : Nat) ≤ 16*(N:Int)+8*((3*k+4)*j : Nat) := by
      induction j with
      | zero => rw [Nat.add_zero,Nat.mul_zero]; omega
      | succ j ih' =>
        have b := h.upper (N+j) (by omega)
        have c := h.below (N+j) (by omega)
        have d := s_le_of_lt_pow (k+1) (y (N+j)).toNat (by omega)
        have l := ih' (by omega)
        have short : 8*((3*k+4)*J) ≤ 8*N := by omega
        rw [← Nat.add_assoc,Nat.mul_succ]
        unfold F at b
        omega
    have late (j : Nat) (hj' : J ≤ j) (hj'' : j ≤ N) :
        f j (y (N+j)-(2*N:Nat)).toNat := by
      induction hj' with
      | refl =>
        have e := early J (by omega)
        exact (hf J (by omega)).1 _ (by omega)
      | @step j hj' ih' =>
        change J ≤ j at hj'
        have t := ih' (by omega)
        have b := h.upper (N+j) (by omega)
        have c : rho (N+j)=2+rho j := rhoTranslate hj''
        have l := hf j hj'
        have r := hf (j+1) (by omega)
        change f (j+1) (y (N+j+1)-(2*N:Nat)).toNat
        by_cases u : (y (N+j)).toNat < 2*N
        · have d := s_le_of_lt_pow (k+1) (y (N+j)).toNat (by omega)
          unfold F at b
          exact r.1 _ (by omega)
        let z := (y (N+j)-(2*N:Nat)).toNat
        have hz : z ≤ U := l.2.1 _ t
        have d := s_prefix 2 k z (by change z < N; omega)
        rw [small 2 (by decide)] at d
        change s (2*N+z) = 2+s z at d
        rw [show 2*N+z=(y (N+j)).toNat by unfold z; omega] at d
        have g := h.inside (N+j) (by omega) (by omega)
        rw [show (y (N+j+1)-(2*N:Nat)).toNat = F z+1-(rho j+0) by
          unfold F at *
          unfold z at *
          omega]
        exact l.2.2.1 _ t trivial
    have e := late N (by omega) (by omega)
    have b := (hf N (by omega)).2.1 _ e
    rw [hn,show L (k+1)=N+N by omega]
    omega
end Quaternary.Stride

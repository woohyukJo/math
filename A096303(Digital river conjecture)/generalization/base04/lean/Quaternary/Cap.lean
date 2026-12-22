import Quaternary.Lag6
import Quaternary.CapLate
namespace Quaternary

theorem Lag.upper {k : Nat} {y : Nat → Int} (h : Lag k y) (i : Nat) (hi : i<4^k) :
    y (i+1)+s i ≤ max (3*(k:Int)-1) ((F (y i).toNat : Int)+1) := by
  by_cases p : 0 ≤ y i
  · have := h.inside i hi p
    omega
  have := h.enter i hi (by omega)
  omega

theorem digitUnder {k d x : Nat} (hd : d ≤ 4) (hx : x < d*4^k) :
    s x ≤ 3*k+d-1 := by
  have a := s_prefix (x/4^k) k (x%4^k) (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  rw [Nat.mul_comm,Nat.div_add_mod] at a
  have b : x/4^k < d := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr hx
  have c := s_le_of_lt_pow k (x%4^k) (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  rw [small (x/4^k) (by omega)] at a
  omega

theorem subLag {k : Nat} (hk : 6 ≤ k) {y : Nat → Int} (h : Lag (k+1) y) :
    Lag k (fun i => y (2*4^k+i)-(2*4^k:Nat)) := by
  let N := 4^k
  have hn : 4^(k+1)=4*N := by rw [Nat.pow_succ]; unfold N; omega
  have hbig : 4^6 ≤ N := Nat.pow_le_pow_right (by decide) hk
  constructor
  · intro i hi
    change i ≤ N at hi
    have := h.below (2*N+i) (by omega)
    change y (2*N+i)-(2*N:Nat) < i
    omega
  · intro i hi l
    change i < N at hi
    change 0 ≤ y (2*N+i)-(2*N:Nat) at l
    have a := h.below (2*N+i) (by omega)
    have t := h.inside (2*N+i) (by omega) (by omega)
    let z := (y (2*N+i)-(2*N:Nat)).toNat
    have b := s_prefix 2 k i hi
    have c := s_prefix 2 k z (by change _ < N; unfold z; omega)
    change s (2*N+z)=_ at c
    rw [show 2*N+z=(y (2*N+i)).toNat by unfold z; omega] at c
    change s (2*N+i)=_ at b
    change y (2*N+(i+1))-(2*N:Nat)+s i = (F z:Int)+1
    rw [← Nat.add_assoc]
    unfold F at *
    unfold z at *
    omega
  · intro i hi l
    change i < N at hi
    change y (2*N+i)-(2*N:Nat) < 0 at l
    have t := h.upper (2*N+i) (by omega)
    have d := digitUnder (d := 2) (k := k) (x := (y (2*N+i)).toNat) (by decide)
      (by change _ < 2*N; omega)
    have b := s_prefix 2 k i hi
    rw [small 2 (by decide)] at b
    change s (2*N+i)=_ at b
    change y (2*N+(i+1))-(2*N:Nat)+s i ≤ 3*(k:Int)-1
    rw [← Nat.add_assoc]
    unfold F at t
    omega

theorem cap {k : Nat} (hk : 6 ≤ k) {y : Nat → Int} (h : Lag k y) :
    8*y (4^k) ≤ 7*((4^k : Nat) : Int) := by
  induction hk generalizing y with
  | refl => have := lag6 h; change 8*y 4096 ≤ _; omega
  | @step k hk ih =>
    change 6 ≤ k at hk
    let N := 4^k
    have hn : 4^(k+1)=4*N := by rw [Nat.pow_succ]; unfold N; omega
    have a := lin40 k (by omega)
    change _ ≤ N at a
    obtain ⟨H,U,J,⟨f,hf⟩,hh,hu,hj,hl⟩ := capLate k hk
    change 2*U ≤ N at hu
    change J < N at hl
    have sub := subLag hk h
    have init : 8*y (3*N)+8*((3*k+4)*J : Nat) ≤ 24*(N:Int) := by
      split at hj
      · subst k
        have r := lag6 sub
        change y (2*4096+4096)-(2*4096:Nat) < 0 at r
        rw [show 2*4096+4096=3*N by rfl] at r
        unfold N at *
        omega
      have t := ih sub
      change 8*(y (2*N+N)-(2*N:Nat)) ≤ 7*(N:Int) at t
      rw [show 2*N+N=3*N by omega] at t
      omega
    have early (j : Nat) (hj' : j ≤ J) :
        8*y (3*N+j)+8*((3*k+4)*J : Nat) ≤ 24*(N:Int)+8*((3*k+4)*j : Nat) := by
      induction j with
      | zero => rw [Nat.add_zero,Nat.mul_zero]; omega
      | succ j ih' =>
        have b := h.upper (3*N+j) (by omega)
        have c := h.below (3*N+j) (by omega)
        have d := s_le_of_lt_pow (k+1) (y (3*N+j)).toNat (by omega)
        have l := ih' (by omega)
        have short : 8*((3*k+4)*J) ≤ 8*N := by split at hj <;> omega
        rw [← Nat.add_assoc,Nat.mul_succ]
        unfold F at b
        omega
    have late (j : Nat) (hj' : J ≤ j) (hj'' : j ≤ N) :
        f j (y (3*N+j)-(3*N:Nat)).toNat := by
      induction hj' with
      | refl =>
        have e := early J (by omega)
        exact (hf J (by omega)).1 _ (by omega)
      | @step j hj' ih' =>
        change J ≤ j at hj'
        have t := ih' (by omega)
        have b := h.upper (3*N+j) (by omega)
        have c := s_prefix 3 k j hj''
        rw [small 3 (by decide)] at c
        change s (3*N+j) = 3+s j at c
        have l := hf j hj'
        have r := hf (j+1) (by omega)
        change f (j+1) (y (3*N+j+1)-(3*N:Nat)).toNat
        by_cases u : (y (3*N+j)).toNat < 3*N
        · have d := s_le_of_lt_pow (k+1) (y (3*N+j)).toNat (by omega)
          unfold F at b
          exact r.1 _ (by omega)
        let z := (y (3*N+j)-(3*N:Nat)).toNat
        have hz : z ≤ U := l.2.1 _ t
        have d := s_prefix 3 k z (by change z < N; omega)
        rw [small 3 (by decide)] at d
        change s (3*N+z) = 3+s z at d
        rw [show 3*N+z=(y (3*N+j)).toNat by unfold z; omega] at d
        have g := h.inside (3*N+j) (by omega) (by omega)
        rw [show (y (3*N+j+1)-(3*N:Nat)).toNat = F z+1-(s j+0) by
          unfold F at *
          unfold z at *
          omega]
        exact l.2.2 _ t
    have e := late N (by omega) (by omega)
    have b := (hf N (by omega)).2.1 _ e
    rw [hn,show 4*N=3*N+N by omega]
    omega
end Quaternary

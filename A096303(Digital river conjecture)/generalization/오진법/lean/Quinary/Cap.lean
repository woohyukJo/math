import Quinary.Lag5
import Quinary.CapLate
namespace Quinary

theorem Lag.upper {k : Nat} {y : Nat → Int} (h : Lag k y) (i : Nat) (hi : i<5^k) :
    y (i+1)+s i ≤ max (4*(k:Int)-1) ((F (y i).toNat : Int)+1) := by
  by_cases p : 0 ≤ y i
  · have := h.inside i hi p
    omega
  have := h.enter i hi (by omega)
  omega

theorem digitUnder {k d x : Nat} (hd : d ≤ 5) (hx : x < d*5^k) :
    s x ≤ 4*k+d-1 := by
  have a := s_prefix (x/5^k) k (x%5^k) (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  rw [Nat.mul_comm,Nat.div_add_mod] at a
  have b : x/5^k < d := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr hx
  have c := s_le_of_lt_pow k (x%5^k) (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  rw [small (x/5^k) (by omega)] at a
  omega

theorem subLag {k : Nat} (hk : 5 ≤ k) {y : Nat → Int} (h : Lag (k+1) y) :
    Lag k (fun i => y (3*5^k+i)-(3*5^k:Nat)) := by
  let N := 5^k
  have hn : 5^(k+1)=5*N := by rw [Nat.pow_succ]; unfold N; omega
  have hbig : 5^5 ≤ N := Nat.pow_le_pow_right (by decide) hk
  constructor
  · intro i hi
    change i ≤ N at hi
    have := h.below (3*N+i) (by omega)
    change y (3*N+i)-(3*N:Nat) < i
    omega
  · intro i hi l
    change i < N at hi
    change 0 ≤ y (3*N+i)-(3*N:Nat) at l
    have a := h.below (3*N+i) (by omega)
    have t := h.inside (3*N+i) (by omega) (by omega)
    let z := (y (3*N+i)-(3*N:Nat)).toNat
    have b := s_prefix 3 k i hi
    have c := s_prefix 3 k z (by change _ < N; unfold z; omega)
    change s (3*N+z)=_ at c
    rw [show 3*N+z=(y (3*N+i)).toNat by unfold z; omega] at c
    change s (3*N+i)=_ at b
    change y (3*N+(i+1))-(3*N:Nat)+s i = (F z:Int)+1
    rw [← Nat.add_assoc]
    unfold F at *
    unfold z at *
    omega
  · intro i hi l
    change i < N at hi
    change y (3*N+i)-(3*N:Nat) < 0 at l
    have t := h.upper (3*N+i) (by omega)
    have d := digitUnder (d := 3) (k := k) (x := (y (3*N+i)).toNat) (by decide)
      (by change _ < 3*N; omega)
    have b := s_prefix 3 k i hi
    rw [small 3 (by decide)] at b
    change s (3*N+i)=_ at b
    change y (3*N+(i+1))-(3*N:Nat)+s i ≤ 4*(k:Int)-1
    rw [← Nat.add_assoc]
    unfold F at t
    omega

theorem cap {k : Nat} (hk : 5 ≤ k) {y : Nat → Int} (h : Lag k y) :
    10*y (5^k) ≤ 9*((5^k : Nat) : Int) := by
  induction hk generalizing y with
  | refl => have := lag5 h; change 10*y 3125 ≤ _; omega
  | @step k hk ih =>
    change 5 ≤ k at hk
    let N := 5^k
    have hn : 5^(k+1)=5*N := by rw [Nat.pow_succ]; unfold N; omega
    have a := lin40 k (by omega)
    change _ ≤ N at a
    obtain ⟨H,U,J,⟨f,hf⟩,hh,hu,hj,hl⟩ := capLate k hk
    change 2*U ≤ N at hu
    change J < N at hl
    have sub := subLag hk h
    have init : 10*y (4*N)+10*((4*k+5)*J : Nat) ≤ 40*(N:Int) := by
      split at hj
      · subst k
        have r := lag5 sub
        change y (3*3125+3125)-(3*3125:Nat) < 0 at r
        rw [show 3*3125+3125=4*N by rfl] at r
        unfold N at *
        omega
      have t := ih sub
      change 10*(y (3*N+N)-(3*N:Nat)) ≤ 9*(N:Int) at t
      rw [show 3*N+N=4*N by omega] at t
      omega
    have early (j : Nat) (hj' : j ≤ J) :
        10*y (4*N+j)+10*((4*k+5)*J : Nat) ≤ 40*(N:Int)+10*((4*k+5)*j : Nat) := by
      induction j with
      | zero => rw [Nat.add_zero,Nat.mul_zero]; omega
      | succ j ih' =>
        have b := h.upper (4*N+j) (by omega)
        have c := h.below (4*N+j) (by omega)
        have d := s_le_of_lt_pow (k+1) (y (4*N+j)).toNat (by omega)
        have l := ih' (by omega)
        have short : 10*((4*k+5)*J) ≤ 10*N := by split at hj <;> omega
        rw [← Nat.add_assoc,Nat.mul_succ]
        unfold F at b
        omega
    have late (j : Nat) (hj' : J ≤ j) (hj'' : j ≤ N) :
        f j (y (4*N+j)-(4*N:Nat)).toNat := by
      induction hj' with
      | refl =>
        have e := early J (by omega)
        exact (hf J (by omega)).1 _ (by omega)
      | @step j hj' ih' =>
        change J ≤ j at hj'
        have t := ih' (by omega)
        have b := h.upper (4*N+j) (by omega)
        have c := s_prefix 4 k j hj''
        rw [small 4 (by decide)] at c
        change s (4*N+j) = 4+s j at c
        have l := hf j hj'
        have r := hf (j+1) (by omega)
        change f (j+1) (y (4*N+j+1)-(4*N:Nat)).toNat
        by_cases u : (y (4*N+j)).toNat < 4*N
        · have d := s_le_of_lt_pow (k+1) (y (4*N+j)).toNat (by omega)
          unfold F at b
          exact r.1 _ (by omega)
        let z := (y (4*N+j)-(4*N:Nat)).toNat
        have hz : z ≤ U := l.2.1 _ t
        have d := s_prefix 4 k z (by change z < N; omega)
        rw [small 4 (by decide)] at d
        change s (4*N+z) = 4+s z at d
        rw [show 4*N+z=(y (4*N+j)).toNat by unfold z; omega] at d
        have g := h.inside (4*N+j) (by omega) (by omega)
        rw [show (y (4*N+j+1)-(4*N:Nat)).toNat = F z+1-(s j+0) by
          unfold F at *
          unfold z at *
          omega]
        exact l.2.2 _ t
    have e := late N (by omega) (by omega)
    have b := (hf N (by omega)).2.1 _ e
    rw [hn,show 5*N=4*N+N by omega]
    omega
end Quinary

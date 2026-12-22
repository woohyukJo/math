import Nonary.CapLate
namespace Nonary

structure Lag (k : Nat) (y : Nat → Int) : Prop where
  below : ∀ i ≤ 9^k, y i < i
  inside : ∀ i < 9^k, 0 ≤ y i → y (i+1)+s i = (F (y i).toNat : Int)+1
  enter : ∀ i < 9^k, y i < 0 → y (i+1)+s i ≤ 8*(k:Int)-1
  aligned : ∀ i ≤ 9^k, 0 ≤ y i → (y i).toNat%8=i%8

theorem lag5 {y : Nat → Int} (h : Lag 5 y) : y 59049 ≤ 843 := by
  obtain ⟨f,b,hf⟩ := late100
  have aux (i : Nat) (hi : 100 ≤ i) (hu : i ≤ 59049) : f i (y i).toNat := by
    induction hi with
    | refl => exact b _ (by have := h.below 100 (by decide); omega)
    | @step i hi ih =>
      change 100 ≤ i at hi
      change f (i+1) (y (i+1)).toNat
      by_cases neg : y i < 0
      · have t := h.enter i hu neg
        exact (hf (i+1) (by omega)).1 _ (by omega)
      have u := h.inside i hu (by omega)
      change f (i+1) (y (i+1)).toNat
      rw [show (y (i+1)).toNat = F (y i).toNat+1-s i by omega]
      exact (hf i hi).2.2 _ (ih (by omega)) (h.aligned i (by change _ ≤ 59049;omega) (by omega))
  have := (hf 59049 (by decide)).2.1 _ (aux 59049 (by decide) (by decide))
  omega

theorem Lag.upper {k : Nat} {y : Nat → Int} (h : Lag k y) (i : Nat) (hi : i<9^k) :
    y (i+1)+s i ≤ max (8*(k:Int)-1) ((F (y i).toNat : Int)+1) := by
  by_cases p : 0 ≤ y i
  · have := h.inside i hi p
    omega
  have := h.enter i hi (by omega)
  omega

theorem digitUnder {k d x : Nat} (hd : d ≤ 9) (hx : x < d*9^k) :
    s x ≤ 8*k+d-1 := by
  have a := s_prefix (x/9^k) k (x%9^k) (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  rw [Nat.mul_comm,Nat.div_add_mod] at a
  have b : x/9^k < d := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr hx
  have c := s_le_of_lt_pow k (x%9^k) (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  rw [small (x/9^k) (by omega)] at a
  omega

theorem subLag {k : Nat} (hk : 5 ≤ k) {y : Nat → Int} (h : Lag (k+1) y) :
    Lag k (fun i => y (7*9^k+i)-(7*9^k:Nat)) := by
  let N := 9^k
  have hn : 9^(k+1)=9*N := by rw [Nat.pow_succ]; unfold N; omega
  have hbig : 9^5 ≤ N := Nat.pow_le_pow_right (by decide) hk
  constructor
  · intro i hi
    change i ≤ N at hi
    have := h.below (7*N+i) (by omega)
    change y (7*N+i)-(7*N:Nat) < i
    omega
  · intro i hi l
    change i < N at hi
    change 0 ≤ y (7*N+i)-(7*N:Nat) at l
    have a := h.below (7*N+i) (by omega)
    have t := h.inside (7*N+i) (by omega) (by omega)
    let z := (y (7*N+i)-(7*N:Nat)).toNat
    have b := s_prefix 7 k i hi
    have c := s_prefix 7 k z (by change _ < N; unfold z; omega)
    change s (7*N+z)=_ at c
    rw [show 7*N+z=(y (7*N+i)).toNat by unfold z; omega] at c
    change s (7*N+i)=_ at b
    change y (7*N+(i+1))-(7*N:Nat)+s i = (F z:Int)+1
    rw [← Nat.add_assoc]
    unfold F at *
    unfold z at *
    omega
  · intro i hi l
    change i < N at hi
    change y (7*N+i)-(7*N:Nat) < 0 at l
    have t := h.upper (7*N+i) (by omega)
    have d := digitUnder (d := 7) (k := k) (x := (y (7*N+i)).toNat) (by decide)
      (by change _ < 7*N; omega)
    have b := s_prefix 7 k i hi
    rw [small 7 (by decide)] at b
    change s (7*N+i)=_ at b
    change y (7*N+(i+1))-(7*N:Nat)+s i ≤ 8*(k:Int)-1
    rw [← Nat.add_assoc]
    unfold F at t
    omega

  · intro i hi l
    change i ≤ N at hi
    have e := h.aligned (7*N+i) (by omega) (by change 0 ≤ y (7*N+i)-(7*N:Nat) at l;omega)
    change 0 ≤ y (7*N+i)-(7*N:Nat) at l
    change (y (7*N+i)-(7*N:Nat)).toNat%8=i%8
    omega

theorem capStrong {k : Nat} (hk : 5 ≤ k) {y : Nat → Int} (h : Lag k y) :
    18*y (9^k) ≤ (if k=5 then 16 else 17)*((9^k : Nat) : Int) := by
  induction hk generalizing y with
  | refl => have := lag5 h; change 18*y 59049 ≤ 16*59049; omega
  | @step k hk ih =>
    change 5 ≤ k at hk
    let N := 9^k
    have hn : 9^(k+1)=9*N := by rw [Nat.pow_succ]; unfold N; omega
    have a := lin40 k (by omega)
    change _ ≤ N at a
    obtain ⟨H,U,J,⟨f,hf⟩,hh,hu,hj,hl⟩ := capLate k hk
    change 2*U ≤ N at hu
    change J < N at hl
    have sub := subLag hk h
    have init : 18*y (8*N)+18*((8*k+9)*J : Nat) ≤ 144*(N:Int) := by
      have t := ih sub
      change 18*(y (7*N+N)-(7*N:Nat)) ≤ (if k=5 then 16 else 17)*(N:Int) at t
      rw [show 7*N+N=8*N by omega] at t
      split at t <;> split at hj <;> omega
    have early (j : Nat) (hj' : j ≤ J) :
        18*y (8*N+j)+18*((8*k+9)*J : Nat) ≤ 144*(N:Int)+18*((8*k+9)*j : Nat) := by
      induction j with
      | zero => rw [Nat.add_zero,Nat.mul_zero]; omega
      | succ j ih' =>
        have b := h.upper (8*N+j) (by omega)
        have c := h.below (8*N+j) (by omega)
        have d := s_le_of_lt_pow (k+1) (y (8*N+j)).toNat (by omega)
        have l := ih' (by omega)
        have short : 18*((8*k+9)*J) ≤ 2*N := by split at hj <;> omega
        rw [← Nat.add_assoc,Nat.mul_succ]
        unfold F at b
        omega
    have late (j : Nat) (hj' : J ≤ j) (hj'' : j ≤ N) :
        f j (y (8*N+j)-(8*N:Nat)).toNat := by
      induction hj' with
      | refl =>
        have e := early J (by omega)
        exact (hf J (by omega)).1 _ (by omega)
      | @step j hj' ih' =>
        change J ≤ j at hj'
        have t := ih' (by omega)
        have b := h.upper (8*N+j) (by omega)
        have c := s_prefix 8 k j hj''
        rw [small 8 (by decide)] at c
        change s (8*N+j) = 8+s j at c
        have l := hf j hj'
        have r := hf (j+1) (by omega)
        change f (j+1) (y (8*N+j+1)-(8*N:Nat)).toNat
        by_cases u : (y (8*N+j)).toNat < 8*N
        · have d := s_le_of_lt_pow (k+1) (y (8*N+j)).toNat (by omega)
          unfold F at b
          exact r.1 _ (by omega)
        let z := (y (8*N+j)-(8*N:Nat)).toNat
        have hz : z ≤ U := l.2.1 _ t
        have d := s_prefix 8 k z (by change z < N; omega)
        rw [small 8 (by decide)] at d
        change s (8*N+z) = 8+s z at d
        rw [show 8*N+z=(y (8*N+j)).toNat by unfold z; omega] at d
        have g := h.inside (8*N+j) (by omega) (by omega)
        rw [show (y (8*N+j+1)-(8*N:Nat)).toNat = F z+1-(s j+0) by
          unfold F at *
          unfold z at *
          omega]
        have align := h.aligned (8*N+j) (by omega) (by omega)
        exact l.2.2 _ t (by unfold z;omega)
    have e := late N (by omega) (by omega)
    have b := (hf N (by omega)).2.1 _ e
    rw [hn,show 9*N=8*N+N by omega]
    rw [if_neg (by omega : k+1 ≠ 5)]
    omega

theorem cap {k : Nat} (hk : 5 ≤ k) {y : Nat → Int} (h : Lag k y) :
    18*y (9^k) ≤ 17*((9^k : Nat) : Int) := by
  have := grows k
  have t := capStrong hk h
  split at t <;> omega
end Nonary

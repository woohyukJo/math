import Quinary.Size
import Quinary.Checkpoint
namespace Quinary

def Neutral (v : Nat → Nat) (A : Nat) :=
  (∀ i ≤ A, v i < A) ∧ ∀ i < A, v (i+1)+2+s i=F (v i)

theorem addThree (k x : Nat) (hx : x < 2*5^k) : s (3*5^k+x) = 3+s x := by
  have a : x/5^k < 2 := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr hx
  exact translated k x 3 (by omega)

theorem under19 (k x : Nat) (hx : x < 19*5^k) : s x ≤ 4*k+6 := by
  have a := s_prefix (x/5^k) k (x%5^k) (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  rw [Nat.mul_comm,Nat.div_add_mod] at a
  have b : x/5^k < 19 := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr hx
  have c := s_le_of_lt_pow k (x%5^k) (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  have d : s (x/5^k) ≤ 6 := by
    generalize x/5^k = j at b ⊢
    rw [s_eq j,small (j/5) (by omega)]
    omega
  omega

theorem translateFirst {k : Nat} (hk : 5 ≤ k) {v : Nat → Nat}
    (n : Neutral v (25*5^k)) : 50*v (5*5^k) ≤ 199*(5*5^k) := by
  let L := 5^k
  let x := fun i => (v i : Int)-(15*L : Nat)
  have eq : 5^(k+1) = 5*L := by rw [Nat.pow_succ]; unfold L; omega
  change Neutral v (25*L) at n
  have diag : Diag x 0 (2*5^(k+1)) := by
    intro i _ hi l u
    have b := n.2 i (by omega)
    have c := addThree (k+1) (x i).toNat (by omega)
    rw [eq,show 3*(5*L)+(x i).toNat=v i by unfold x at *; omega] at c
    unfold x F at *
    omega
  have below (i : Nat) (hi : i ≤ 2*5^(k+1)) : x i < i := by
    by_cases h : (i:Int) ≤ x i
    · obtain ⟨j,_,r,e⟩ := forced (v := x) (m := k+1) (d := 2) rfl (by decide)
        (fun t _ => diag t (by omega)) hi h
      have := n.1 j (by omega)
      unfold x at *
      omega
    omega
  let y := fun j => (v (4*L+j) : Int)-(19*L : Nat)
  have lag : Lag k y := by
    constructor
    · intro i hi
      change i ≤ L at hi
      have b := below (4*L+i) (by omega)
      unfold y x at *
      omega
    · intro i hi hv
      change i < L at hi
      have t := n.2 (4*L+i) (by omega)
      have d := s_prefix 4 k i hi
      rw [small 4 (by decide)] at d
      change s (4*L+i)=4+s i at d
      let z := v (4*L+i)
      change v (4*L+i+1)+2+s (4*L+i)=F z at t
      have u := below (4*L+i) (by omega)
      change (z:Int)-(15*L:Nat) < ((4*L+i:Nat):Int) at u
      change 0 ≤ (z:Int)-(19*L:Nat) at hv
      unfold y
      rw [← Nat.add_assoc]
      change (v (4*L+i+1):Int)-(19*L:Nat)+s i = (F ((z:Int)-(19*L:Nat)).toNat:Int)+1
      have b := s_prefix 19 k (z-19*L) (by change _ < L; omega)
      have f : s 19=7 := by
        change s (5*3+4) = 7
        rw [s_digit 3 4 (by decide),small 3 (by decide)]
      change s (19*L+(z-19*L))=s 19+s (z-19*L) at b
      rw [show 19*L+(z-19*L)=z by omega,f] at b
      rw [show ((z:Int)-(19*L:Nat)).toNat=z-19*L by omega]
      unfold F at *
      omega
    intro i hi hv
    change i < L at hi
    unfold y at *
    rw [← Nat.add_assoc]
    have t := n.2 (4*L+i) (by omega)
    have d := s_prefix 4 k i hi
    rw [small 4 (by decide)] at d
    change s (4*L+i)=4+s i at d
    have b := under19 k (v (4*L+i)) (by change _ < 19*L; omega)
    unfold F at t
    omega
  have c := cap hk lag
  change 10*((v (4*L+L):Int)-(19*L:Nat)) ≤ 9*(L:Int) at c
  change 50*v (5*L) ≤ 199*(5*L)
  rw [show 4*L+L=5*L by omega] at c
  omega

end Quinary

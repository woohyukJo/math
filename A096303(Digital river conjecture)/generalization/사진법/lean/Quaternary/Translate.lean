import Quaternary.Size
import Quaternary.Checkpoint
namespace Quaternary

def Neutral (v : Nat → Nat) (A : Nat) :=
  (∀ i ≤ A, v i < A) ∧ ∀ i < A, v (i+1)+1+s i=F (v i)

theorem addTwo (k x : Nat) (hx : x < 2*4^k) : s (2*4^k+x) = 2+s x := by
  have a : x/4^k < 2 := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr hx
  exact translated k x 2 (by omega)

theorem under11 (k x : Nat) (hx : x < 11*4^k) : s x ≤ 3*k+4 := by
  have a := s_prefix (x/4^k) k (x%4^k) (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  rw [Nat.mul_comm,Nat.div_add_mod] at a
  have b : x/4^k < 11 := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr hx
  have c := s_le_of_lt_pow k (x%4^k) (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  have d : s (x/4^k) ≤ 4 := by
    generalize x/4^k = j at b ⊢
    rw [s_eq j,small (j/4) (by omega)]
    omega
  omega

theorem translateFirst {k : Nat} (hk : 6 ≤ k) {v : Nat → Nat}
    (n : Neutral v (16*4^k)) : 32*v (4*4^k) ≤ 95*(4*4^k) := by
  let L := 4^k
  let x := fun i => (v i : Int)-(8*L : Nat)
  have eq : 4^(k+1) = 4*L := by rw [Nat.pow_succ]; unfold L; omega
  change Neutral v (16*L) at n
  have diag : Diag x 0 (2*4^(k+1)) := by
    intro i _ hi l u
    have b := n.2 i (by omega)
    have c := addTwo (k+1) (x i).toNat (by omega)
    rw [eq,show 2*(4*L)+(x i).toNat=v i by unfold x at *; omega] at c
    unfold x F at *
    omega
  have below (i : Nat) (hi : i ≤ 2*4^(k+1)) : x i < i := by
    by_cases h : (i:Int) ≤ x i
    · obtain ⟨j,_,r,e⟩ := forced (v := x) (m := k+1) (d := 2) rfl (by decide)
        (fun t _ => diag t (by omega)) hi h
      have := n.1 j (by omega)
      unfold x at *
      omega
    omega
  let y := fun j => (v (3*L+j) : Int)-(11*L : Nat)
  have lag : Lag k y := by
    constructor
    · intro i hi
      change i ≤ L at hi
      have b := below (3*L+i) (by omega)
      unfold y x at *
      omega
    · intro i hi hv
      change i < L at hi
      have t := n.2 (3*L+i) (by omega)
      have d := s_prefix 3 k i hi
      rw [small 3 (by decide)] at d
      change s (3*L+i)=3+s i at d
      let z := v (3*L+i)
      change v (3*L+i+1)+1+s (3*L+i)=F z at t
      have u := below (3*L+i) (by omega)
      change (z:Int)-(8*L:Nat) < ((3*L+i:Nat):Int) at u
      change 0 ≤ (z:Int)-(11*L:Nat) at hv
      unfold y
      rw [← Nat.add_assoc]
      change (v (3*L+i+1):Int)-(11*L:Nat)+s i = (F ((z:Int)-(11*L:Nat)).toNat:Int)+1
      have b := s_prefix 11 k (z-11*L) (by change _ < L; omega)
      have f : s 11=5 := by
        change s (4*2+3) = 5
        rw [s_digit 2 3 (by decide),small 2 (by decide)]
      change s (11*L+(z-11*L))=s 11+s (z-11*L) at b
      rw [show 11*L+(z-11*L)=z by omega,f] at b
      rw [show ((z:Int)-(11*L:Nat)).toNat=z-11*L by omega]
      unfold F at *
      omega
    intro i hi hv
    change i < L at hi
    unfold y at *
    rw [← Nat.add_assoc]
    have t := n.2 (3*L+i) (by omega)
    have d := s_prefix 3 k i hi
    rw [small 3 (by decide)] at d
    change s (3*L+i)=3+s i at d
    have b := under11 k (v (3*L+i)) (by change _ < 11*L; omega)
    unfold F at t
    omega
  have c := cap hk lag
  change 8*((v (3*L+L):Int)-(11*L:Nat)) ≤ 7*(L:Int) at c
  change 32*v (4*L) ≤ 95*(4*L)
  rw [show 3*L+L=4*L by omega] at c
  omega

end Quaternary

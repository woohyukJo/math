import Ternary.Size
namespace Ternary

def Neutral (v : Nat → Nat) (A : Nat) :=
  (∀ i ≤ A, v i < A) ∧ ∀ i < A, v (i+1)+s i=F (v i)

theorem translateFirst {k : Nat} (hk : 8 ≤ k) {v : Nat → Nat}
    (n : Neutral v (9*3^k)) : 10*v (3*3^k) ≤ 19*(3*3^k) := by
  let L := 3^k
  let x := fun i => (v i : Int)-(3*L : Nat)
  have eq : 3^(k+1) = 3*L := by rw [Nat.pow_succ]; unfold L; omega
  change Neutral v (9*L) at n
  have diag : Diag x 0 (2*3^(k+1)) := by
    intro i _ hi l u
    have b := n.2 i (by omega)
    have c := translated (k+1) (x i).toNat (by omega)
    rw [eq,show 3*L+(x i).toNat=v i by unfold x at *; omega] at c
    unfold x F at *
    omega
  have below (i : Nat) (hi : i ≤ 2*3^(k+1)) : x i < i := by
    by_cases h : (i:Int) ≤ x i
    · obtain ⟨j,_,r,e⟩ := forced (v := x) (m := k+1) (d := 2) rfl (by decide)
        (fun t _ => diag t (by omega)) hi h
      have := n.1 j (by omega)
      unfold x at *
      omega
    omega
  let y := fun j => (v (2*L+j) : Int)-(5*L : Nat)
  have lag : Lag k y := by
    constructor
    · intro i hi
      change i ≤ L at hi
      have b := below (2*L+i) (by omega)
      unfold y x at *
      omega
    intro i hi
    change i < L at hi
    have t := n.2 (2*L+i) (by omega)
    have d := s_prefix 2 k i hi
    rw [small 2 (by decide)] at d
    change s (2*L+i)=2+s i at d
    let z := v (2*L+i)
    change v (2*L+i+1)+s (2*L+i)=F z at t
    have u := below (2*L+i) (by omega)
    change (z:Int)-(3*L:Nat) < ((2*L+i:Nat):Int) at u
    unfold y
    rw [← Nat.add_assoc]
    change (v (2*L+i+1):Int)-(5*L:Nat)+s i ≤ max _ ((F ((z:Int)-(5*L:Nat)).toNat:Int)+1)
    by_cases h : z < 5*L
    · have hz : s z ≤ 2*k+2 := by
        by_cases r : z < 3*L
        · exact s_le_of_lt_pow (k+1) z (by omega)
        have w := translated (k+1) (z-3*L) (by omega)
        rw [eq,show 3*L+(z-3*L)=z by omega] at w
        have w' := (doubleBlock k (z-3*L) (by change z-3*L<2*L; omega)).1
        omega
      unfold F at t
      omega
    have b := s_prefix 5 k (z-5*L) (by change _ < L; omega)
    have f : s 5=3 := by
      change s (3*1+2) = 3
      rw [s_trit 1 2 (by decide),small 1 (by decide)]
    change s (5*L+(z-5*L))=s 5+s (z-5*L) at b
    rw [show 5*L+(z-5*L)=z by omega,f] at b
    rw [show ((z:Int)-(5*L:Nat)).toNat=z-5*L by omega]
    unfold F at *
    omega
  have c := cap hk lag
  change 10*((v (2*L+L):Int)-(5*L:Nat)) ≤ 7*(L:Int) at c
  change 10*v (3*L) ≤ 19*(3*L)
  rw [show 2*L+L=3*L by omega] at c
  omega

end Ternary

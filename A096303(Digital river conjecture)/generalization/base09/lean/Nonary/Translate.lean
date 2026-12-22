import Nonary.Size
import Nonary.Gap
namespace Nonary

def Neutral (v : Nat → Nat) (A : Nat) :=
  (∀ i ≤ A, v i < A) ∧ ∀ i < A, v (i+1)+6+s i=F (v i)

theorem addSeven (k x : Nat) (hx : x < 2*9^k) : s (7*9^k+x) = 7+s x := by
  have a : x/9^k < 2 := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr hx
  exact translated k x 7 (by omega)

theorem under71 (k x : Nat) (hx : x < 71*9^k) : s x ≤ 8*k+14 := by
  have a := s_prefix (x/9^k) k (x%9^k) (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  rw [Nat.mul_comm,Nat.div_add_mod] at a
  have b : x/9^k < 71 := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr hx
  have c := s_le_of_lt_pow k (x%9^k) (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  have d : s (x/9^k) ≤ 14 := by
    generalize x/9^k = j at b ⊢
    rw [s_eq j,small (j/9) (by omega)]
    omega
  omega

theorem translateFirst {k : Nat} (hk : 5 ≤ k) {v : Nat → Nat}
    (n : Neutral v (81*9^k)) : 162*v (9*9^k) ≤ 1295*(9*9^k) := by
  let L := 9^k
  let x := fun i => (v i : Int)-(63*L : Nat)
  have eq : 9^(k+1) = 9*L := by rw [Nat.pow_succ]; unfold L; omega
  change Neutral v (81*L) at n
  have diag : Diag x 0 (2*9^(k+1)) := by
    intro i _ hi l u
    have b := n.2 i (by omega)
    have c := addSeven (k+1) (x i).toNat (by omega)
    rw [eq,show 7*(9*L)+(x i).toNat=v i by unfold x at *; omega] at c
    unfold x F at *
    omega
  have align (i : Nat) (hi : 3 ≤ i) (hu : i ≤ 81*L) : Aligned i (x i) := by
    have pow : L%8=1 := powMod k
    have turn (j : Nat) (l : j < 81*L) :
        ∃ a : Int, x (j+1)-(j+1:Nat) = 2*(x j-j)+8*a := by
      have t := n.2 j l
      obtain ⟨a,ha⟩ := diff (v j)
      obtain ⟨b,hb⟩ := diff j
      refine ⟨a-b+7+63*((L/8:Nat):Int),?_⟩
      unfold x F at *
      omega
    obtain ⟨a,u⟩ := turn (i-3) (by omega)
    obtain ⟨b,t⟩ := turn (i-2) (by omega)
    obtain ⟨c,o⟩ := turn (i-1) (by omega)
    rw [show i-3+1=i-2 by omega] at u
    rw [show i-2+1=i-1 by omega] at t
    rw [show i-1+1=i by omega] at o
    exact ⟨x (i-3)-(i-3:Nat)+4*a+2*b+c,by omega⟩
  have below (i : Nat) (hi : i ≤ 2*9^(k+1)) : x i < i := by
    by_cases h : (i:Int) ≤ x i
    · obtain ⟨j,_,r,e⟩ := forced (v := x) (m := k+1) (d := 2) rfl (by decide)
        (fun t _ => diag t (by omega)) hi (by
          by_cases l : i≤2
          · exact .inl l
          exact .inr (align i (by omega) (by omega))) h
      have := n.1 j (by omega)
      unfold x at *
      omega
    omega
  let y := fun j => (v (8*L+j) : Int)-(71*L : Nat)
  have lag : Lag k y := by
    constructor
    · intro i hi
      change i ≤ L at hi
      have b := below (8*L+i) (by omega)
      unfold y x at *
      omega
    · intro i hi hv
      change i < L at hi
      have t := n.2 (8*L+i) (by omega)
      have d := s_prefix 8 k i hi
      rw [small 8 (by decide)] at d
      change s (8*L+i)=8+s i at d
      let z := v (8*L+i)
      change v (8*L+i+1)+6+s (8*L+i)=F z at t
      have u := below (8*L+i) (by omega)
      change (z:Int)-(63*L:Nat) < ((8*L+i:Nat):Int) at u
      change 0 ≤ (z:Int)-(71*L:Nat) at hv
      unfold y
      rw [← Nat.add_assoc]
      change (v (8*L+i+1):Int)-(71*L:Nat)+s i = (F ((z:Int)-(71*L:Nat)).toNat:Int)+1
      have b := s_prefix 71 k (z-71*L) (by change _ < L; omega)
      have f : s 71=15 := by
        change s (9*7+8) = 15
        rw [s_digit 7 8 (by decide),small 7 (by decide)]
      change s (71*L+(z-71*L))=s 71+s (z-71*L) at b
      rw [show 71*L+(z-71*L)=z by omega,f] at b
      rw [show ((z:Int)-(71*L:Nat)).toNat=z-71*L by omega]
      unfold F at *
      omega
    case aligned =>
      intro i hi hv
      change i ≤ L at hi
      have p : 9^5 ≤ L := powMono hk
      obtain ⟨a,b⟩ := align (8*L+i) (by omega) (by omega)
      apply Aligned.mod _ hv
      exact ⟨a,by unfold x y at *;omega⟩
    intro i hi hv
    change i < L at hi
    unfold y at *
    rw [← Nat.add_assoc]
    have t := n.2 (8*L+i) (by omega)
    have d := s_prefix 8 k i hi
    rw [small 8 (by decide)] at d
    change s (8*L+i)=8+s i at d
    have b := under71 k (v (8*L+i)) (by change _ < 71*L; omega)
    unfold F at t
    omega
  have c := cap hk lag
  change 18*((v (8*L+L):Int)-(71*L:Nat)) ≤ 17*(L:Int) at c
  change 162*v (9*L) ≤ 1295*(9*L)
  rw [show 8*L+L=9*L by omega] at c
  omega

end Nonary

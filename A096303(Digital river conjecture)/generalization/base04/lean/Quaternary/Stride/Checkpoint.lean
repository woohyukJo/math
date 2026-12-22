import Quaternary.Stride.Return
import Quaternary.Stride.Cap
namespace Quaternary.Stride

def path (l x : Nat) : Nat → Nat
  | 0 => x
  | i+1 => if i < l then x else F (path l x i) + 1 - rho i

theorem pathStart (l x : Nat) : path l x l = x := by
  cases l with
  | zero => rfl
  | succ l => rw [path,if_pos (by omega)]

def Diag (v : Nat → Int) (l B : Nat) :=
  ∀ i, l ≤ i → 2*i < B → 0 ≤ v i → v i < B →
      v (i+1) + rho i = (F (v i).toNat : Int)+1

theorem forced {v : Nat → Int} {l B m d : Nat}
    (eq : B=d*4^m) (hd : d ≤ 3) (h : Diag v l B) (hm : 1≤m) (hl : 2*l+1 < B) (hc : 2*(l:Int)+1 ≤ v l)
    (ph : Fast l (v l).toNat) :
    ∃ i, l ≤ i ∧ 2*i+1 < B ∧ (B:Int) ≤ v i := by
  let w := path l (v l).toNat
  have a : Follows w l := by
    intro i hi
    unfold w
    rw [path,if_neg (by omega)]
  have b : w l = (v l).toNat := pathStart _ _
  obtain ⟨j,u,r,g,safe⟩ := diagonalReturn hd hm a l (by omega) (by rwa [b]) (by omega) (by omega : 2*l+1<d*4^m)
  by_cases ex : ∃ i, l ≤ i ∧ 2*i+1 < B ∧ (B:Int) ≤ v i
  · exact ex
  have ub (i : Nat) (hi : l ≤ i) (hb : 2*i+1 < B) : v i < B := by
    by_cases hx : (B:Int) ≤ v i
    · exact (ex ⟨i,hi,hb,hx⟩).elim
    omega
  have matchPath (i : Nat) (hi : l ≤ i) (hj : i ≤ j) : v i = w i := by
    induction hi with
    | refl => omega
    | @step i hi ih =>
      change l ≤ i at hi
      have t := ih (by omega)
      have c := h i hi (by omega) (by omega) (ub i hi (by omega))
      rw [show (v i).toNat=w i by omega] at c
      have hstep := a i hi
      have hs := safe i hi hj
      change v (i+1) = w (i+1)
      omega
  exact ⟨j,u,by omega,by have := matchPath j u (by omega); omega⟩


theorem lagEnd {k B : Nat} {v : Nat → Int} (hk : 249 ≤ k) (eq : B=4^(k+1))
    (h : Diag v 0 B) (restart : ∀ i, 2*i < B → v i < 0 → v (i+1) ≤ 12*(k+1:Int))
    (ph : ∀ i, 2*i < B → 0≤v i → Fast i (v i).toNat)
    (hu : ∀ i, 3*L k ≤ i → 2*i ≤ B → v i < B) :
    32*v (L (k+1)) ≤ 29*(B:Int) := by
  rw [Nat.pow_succ] at eq
  have ht := twice (by omega : 1≤k)
  have et := twice (by omega : 1≤k+1)
  rw [Nat.pow_succ] at et
  have a := lin40 k (by omega)
  have below (i : Nat) (hi : 3*L k ≤ i) (hb : 2*i < B) : v i < 2*(i:Int)+1 := by
    by_cases he : 2*(i:Int)+1 ≤ v i
    · obtain ⟨j,l,r,g⟩ := forced (v:=v) (m:=k+1) (d:=1)
        (by rw [Nat.one_mul,Nat.pow_succ];omega) (by decide)
        (fun t _ => h t (by omega)) (by omega) (by omega) he (ph i hb (by omega))
      have := hu j (by omega) (by omega)
      omega
    omega
  let y := fun i => v (3*L k+i)-(3*4^k:Nat)
  have lag : Lag k y := by
    constructor
    · intro i hi
      have := below (3*L k+i) (by omega) (by omega)
      unfold y;omega
    · intro i hi l
      unfold y at *
      rw [← Nat.add_assoc]
      have t := hu (3*L k+i) (by omega) (by omega)
      have z := h (3*L k+i) (by omega) (by omega) (by omega) t
      let w := (v (3*L k+i)-(3*4^k:Nat)).toNat
      have d := s_prefix 3 k w (by unfold w;omega)
      rw [show 3*4^k+w=(v (3*L k+i)).toNat by unfold w;omega] at d
      have c := splitRho (by omega) hi 3
      unfold F at *
      unfold w at d
      omega
    intro i hi l
    unfold y at *
    rw [← Nat.add_assoc]
    have c := splitRho (by omega) hi 3
    rw [small 3 (by decide)] at c
    have t := hu (3*L k+i) (by omega) (by omega)
    have u := rhoSmall k i (by omega)
    by_cases neg : v (3*L k+i)<0
    · have := restart (3*L k+i) (by omega) neg
      omega
    have z := h (3*L k+i) (by omega) (by omega) (by omega) t
    have b := digitUnder (d := 3) (k := k) (x := (v (3*L k+i)).toNat) (by decide) (by omega)
    unfold F at z
    omega
  have z := cap (by omega) lag
  unfold y at z
  rw [show 3*L k+L k=L (k+1) by omega] at z
  omega
end Quaternary.Stride

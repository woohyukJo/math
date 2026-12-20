import Ternary.Guard
import Ternary.Cap
namespace Ternary

def path (l x : Nat) : Nat → Nat
  | 0 => x
  | i+1 => if i < l then x else F (path l x i) + 1 - s i

theorem pathStart (l x : Nat) : path l x l = x := by
  cases l with
  | zero => rfl
  | succ l => rw [path,if_pos (by omega)]

def Diag (v : Nat → Int) (l B : Nat) :=
  ∀ i, l ≤ i → i < B → 0 ≤ v i → v i < B →
      v (i+1) + s i = (F (v i).toNat : Int)+1

theorem forced {v : Nat → Int} {l B m d : Nat}
    (eq : B=d*3^m) (hd : d ≤ 2) (h : Diag v l B) (hl : l ≤ B) (hc : (l:Int) ≤ v l) :
    ∃ i, l ≤ i ∧ i ≤ B ∧ (B:Int) ≤ v i := by
  let w := path l (v l).toNat
  have a : Follows w l := by
    intro i hi
    unfold w
    rw [path,if_neg (by omega)]
  have b : w l = (v l).toNat := pathStart _ _
  obtain ⟨j,u,r,g,safe⟩ := returnTheorem hd l a (by omega) (by omega : l ≤ d*3^m)
  by_cases ex : ∃ i, l ≤ i ∧ i ≤ B ∧ (B:Int) ≤ v i
  · exact ex
  have ub (i : Nat) (hi : l ≤ i) (hb : i ≤ B) : v i < B := by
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

/-- No upper exit in the second half implies a strict terminal lag.
    Negative excursions may restart at small values. -/
theorem lagEnd {k B : Nat} {v : Nat → Int} (hk : 8 ≤ k) (eq : B=2*3^k)
    (h : Diag v 0 B) (small : ∀ i < B, v i < 0 → v (i+1) ≤ 6*(k:Int))
    (hu : ∀ i, 3^k ≤ i → i ≤ B → v i < B) :
    8*v B ≤ 7*(B:Int) := by
  let P := 3^k
  have a := linear k (by omega)
  change 16*k+10 < P at a
  change B=2*P at eq
  have below (i : Nat) (hi : P ≤ i) (hb : i ≤ B) : v i < i := by
    by_cases he : (i:Int) ≤ v i
    · obtain ⟨j,l,r,g⟩ := forced (v := v) (m := k) (d := 2) eq (by decide)
        (fun t _ => h t (by omega)) hb he
      have := hu j (by omega) r
      omega
    omega
  let y := fun i => v (P+i)-P
  have lag : Lag k y := by
    constructor
    · intro i hi
      change i ≤ P at hi
      have := below (P+i) (by omega) (by omega)
      unfold y
      omega
    intro i hi
    change i < P at hi
    unfold y
    rw [← Nat.add_assoc]
    have c := translated k i (by change i < 2*P; omega)
    change s (P+i)=1+s i at c
    have t := hu (P+i) (by omega) (by omega)
    have u := s_le_of_lt_pow k i hi
    by_cases neg : v (P+i)<0
    · have := small (P+i) (by omega) neg
      omega
    have z := h (P+i) (by omega) (by omega) (by omega) t
    by_cases l : (v (P+i)).toNat < P
    · have b := s_le_of_lt_pow k _ l
      unfold F at z
      omega
    let w := (v (P+i)-(P:Int)).toNat
    have d := translated k w (by change w<2*P; unfold w; omega)
    change s (P+w)=1+s w at d
    rw [show P+w=(v (P+i)).toNat by unfold w; omega] at d
    unfold F at *
    unfold w at d
    omega
  have z := cap hk lag
  change 10*(v (P+P)-P) ≤ 7*(P:Int) at z
  rw [show P+P=B by omega] at z
  omega

end Ternary

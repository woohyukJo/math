import Quinary.Guard
import Quinary.Cap
namespace Quinary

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
    (eq : B=d*5^m) (hd : d ≤ 4) (h : Diag v l B) (hl : l ≤ B) (hc : (l:Int) ≤ v l) :
    ∃ i, l ≤ i ∧ i ≤ B ∧ (B:Int) ≤ v i := by
  let w := path l (v l).toNat
  have a : Follows w l := by
    intro i hi
    unfold w
    rw [path,if_neg (by omega)]
  have b : w l = (v l).toNat := pathStart _ _
  obtain ⟨j,u,r,g,safe⟩ := returnTheorem hd l a (by omega) (by omega : l ≤ d*5^m)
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

/-- Apply the lag estimate to the last quarter of a preparatory interval. -/
theorem lagEnd {k B : Nat} {v : Nat → Int} (hk : 750 ≤ k) (eq : B=4*5^k)
    (h : Diag v 0 B) (restart : ∀ i < B, v i < 0 → v (i+1) ≤ 12*(k:Int))
    (hu : ∀ i, 3*5^k ≤ i → i ≤ B → v i < B) :
    40*v B ≤ 39*(B:Int) := by
  let P := 5^k
  have a := linear k (by omega)
  change 16*k+10 < P at a
  change B=4*P at eq
  change ∀ i, 3*P ≤ i → i ≤ B → v i < B at hu
  have below (i : Nat) (hi : 3*P ≤ i) (hb : i ≤ B) : v i < i := by
    by_cases he : (i:Int) ≤ v i
    · obtain ⟨j,l,r,g⟩ := forced (v := v) (m := k) (d := 4) eq (by decide)
        (fun t _ => h t (by omega)) hb he
      have := hu j (by omega) r
      omega
    omega
  let y := fun i => v (3*P+i)-(3*P:Nat)
  have lag : Lag k y := by
    constructor
    · intro i hi
      change i ≤ P at hi
      have := below (3*P+i) (by omega) (by omega)
      unfold y at *
      omega
    · intro i hi l
      change i < P at hi
      unfold y at *
      rw [← Nat.add_assoc]
      have t := hu (3*P+i) (by omega) (by omega)
      have z := h (3*P+i) (by omega) (by omega) (by omega) t
      let w := (v (3*P+i)-(3*P:Nat)).toNat
      have d := s_prefix 3 k w (by change w<P; unfold w; omega)
      change s (3*P+w)=s 3+s w at d
      rw [show 3*P+w=(v (3*P+i)).toNat by unfold w; omega] at d
      have c := s_prefix 3 k i hi
      change s (3*P+i) = _ at c
      unfold F at *
      unfold w at d
      omega
    intro i hi l
    change i < P at hi
    unfold y at *
    rw [← Nat.add_assoc]
    have c := s_prefix 3 k i hi
    rw [small 3 (by decide)] at c
    change s (3*P+i)=3+s i at c
    have t := hu (3*P+i) (by omega) (by omega)
    have u := s_le_of_lt_pow k i hi
    by_cases neg : v (3*P+i)<0
    · have := restart (3*P+i) (by omega) neg
      omega
    have z := h (3*P+i) (by omega) (by omega) (by omega) t
    have b := digitUnder (d := 3) (k := k) (x := (v (3*P+i)).toNat) (by decide)
      (by change _<3*P; omega)
    unfold F at z
    omega
  have z := cap (by omega) lag
  change 10*(v (3*P+P)-(3*P:Nat)) ≤ 9*(P:Int) at z
  rw [show 3*P+P=B by omega] at z
  omega
end Quinary

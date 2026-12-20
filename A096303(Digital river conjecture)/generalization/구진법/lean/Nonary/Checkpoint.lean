import Nonary.Guard
import Nonary.Cap
namespace Nonary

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

theorem returnTheorem {m d : Nat} (hd : d ≤ 8)
    {v : Nat → Nat} (t : Nat) (hs : Follows v t)
    (ready : t≤2 ∨ Aligned t (v t)) (ht : t ≤ v t) (hb : t ≤ d*9^m) :
    ∃ i, t ≤ i ∧ i ≤ d*9^m ∧ d*9^m ≤ v i ∧ Safe v t i := by
  rcases ready with l|a
  · have smallRun (n : Nat) (hn : n ≤ 3) :
        t+n ≤ v (t+n) ∧ Safe v t (t+n) ∧
        ∃ a : Int, (v (t+n):Int)-((t+n:Nat):Int) = (2^n)*((v t:Int)-t)+8*a := by
      induction n with
      | zero => exact ⟨ht,fun i h h' => by omega,0,by simp⟩
      | succ n ih =>
        obtain ⟨p,b,r,e⟩ := ih (by omega)
        have u : s (t+n) = t+n := small _ (by omega)
        have q : 2*(t+n) ≤ F (v (t+n)) := by
          unfold F
          by_cases h : v (t+n)<9
          · rw [small _ h];omega
          omega
        obtain ⟨z,hz⟩ := diff (v (t+n))
        rw [← Nat.add_assoc]
        have a := hs (t+n) (by omega)
        refine ⟨by omega,?_,2*r+z,?_⟩
        · intro i hi hj
          by_cases h : i = t+n
          · subst i;omega
          exact b _ hi (by omega)
        rw [Int.pow_succ,Int.mul_comm (2^n) 2,Int.mul_assoc]
        unfold F at *
        omega
    by_cases early : d*9^m < t+3
    · obtain ⟨p,b,_⟩ := smallRun (d*9^m-t) (by omega)
      rw [Nat.add_sub_of_le hb] at p b
      exact ⟨_,hb,Nat.le_refl _,p,b⟩
    obtain ⟨p,b,r,e⟩ := smallRun 3 (by decide)
    have a : Aligned (t+3) (v (t+3)) :=
      ⟨(v t:Int)-t+r,by rw [show (2:Int)^3=8 by decide] at e;omega⟩
    obtain ⟨i,u,j,g,s⟩ := diagonalReturn guards hd hs (t+3) (by omega) a p (by omega : t+3 ≤ d*9^m)
    refine ⟨i,by omega,j,g,?_⟩
    intro q h h'
    by_cases l : q<t+3
    · exact b _ h l
    exact s _ (by omega) h'
  exact diagonalReturn guards hd hs t (by omega) a ht hb

theorem forced {v : Nat → Int} {l B m d : Nat}
    (eq : B=d*9^m) (hd : d ≤ 8) (h : Diag v l B) (hl : l ≤ B) (ready : l≤2 ∨ Aligned l (v l)) (hc : (l:Int) ≤ v l) :
    ∃ i, l ≤ i ∧ i ≤ B ∧ (B:Int) ≤ v i := by
  let w := path l (v l).toNat
  have a : Follows w l := by
    intro i hi
    unfold w
    rw [path,if_neg (by omega)]
  have b : w l = (v l).toNat := pathStart _ _
  obtain ⟨j,u,r,g,safe⟩ := returnTheorem hd l a (by rcases ready with e|e;exact .inl e;rw [b,show ((v l).toNat:Int) = v l by omega];exact .inr e) (by omega) (by omega : l ≤ d*9^m)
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

end Nonary

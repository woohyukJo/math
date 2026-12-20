import Quaternary.Stride.Grid
namespace Quaternary.Stride

theorem firstNegative {a h x B : Nat} (ha : 250≤a) (hh : h=4^a)
    (hb : B=L h) (hx : 2*x≤7*h) (res : x%3=1) :
    ∃ i≤1, ∃ w≤3*h, 2*i+1≤w ∧ Fast i w ∧
      Pos B (i+1) (iter (T (D h)) (i+1) x) (-1-(w:Int)) := by
  have u := lin40 a (by omega)
  have g := gridSize (by omega : 250≤h)
  have b := s_le_of_lt_pow (a+1) x (by rw [Nat.pow_succ];omega)
  have c := digitMod x
  let y := (F x:Int)+1-3*h
  have h1 : Pos B 1 (T (D h) x) y := by
    unfold Pos T D y F
    rw [Nat.one_mul]
    omega
  by_cases n : y<0
  · refine ⟨0,by decide,(-1-y).toNat,?_,?_,?_,?_⟩
    · unfold y F;omega
    · unfold y F at *;omega
    · unfold Fast;unfold y F at *;omega
    rw [show -1-((-1-y).toNat:Int)=y by omega]
    exact h1
  let w := 3*h-4-F y.toNat
  have l : 0≤y ∧ 2*y≤(h:Int)+6*a+8 := by unfold y F at *;omega
  have d := s_le_of_lt_pow a y.toNat (by omega)
  have e := digitMod y.toNat
  refine ⟨1,by decide,w,by unfold w;omega,by unfold w F;omega,?_,?_⟩
  · unfold Fast w F
    unfold y F at *
    omega
  have m := move (by omega : 250≤h) hb (by omega) h1 (by omega) (by omega)
  have z := comp (by omega : 1≤h) (i:=1) (by omega)
  rw [← hb,show rho 1=2 from small 2 (by decide)] at z
  rw [show update (K h) 1 (B-1-1) y= -1-(w:Int) by
    unfold update w F;rw [if_pos (by omega : 0≤y)];omega] at m
  exact m

theorem repeatRow {h x B i w : Nat} (hh : 250≤h) (hb : B=L h)
    (hi : i≤1) (hw : w≤3*h) (hl : 2*i+1≤w) (ph : Fast i w)
    (start : Pos B (i+1) (iter (T (D h)) (i+1) x) (-1-(w:Int))) :
    ∃ q y, 2*q+1<B ∧ -(4*h:Int)≤y ∧ y<0 ∧ Chi (B-q) y ∧
      Pos B q (iter (T (D h)) (q+1) x) y := by
  have g := gridSize hh
  have ht := twice (by omega : 1≤h)
  have ev := evenL (by omega : 1≤h)
  have eq : B=2*4^(h-1) := by
    rw [show 4^h=4^(h-1)*4 by rw [← Nat.pow_succ,show (h-1).succ=h by omega]] at ht
    omega
  let v := path i w
  have f : Follows v i := by intro j hj; unfold v; rw [path,if_neg (by omega)]
  have st : v i=w := pathStart _ _
  have p : Fast i (v i) := by rwa [st]
  obtain ⟨a,l,r,b,safe⟩ := diagonalReturn (d:=2) (m:=h-1) (by decide) (by omega) f i
    (by omega) p (by omega) (by omega)
  obtain ⟨q,lo,up,hq,lt⟩ := earliest (fun j => B≤v j) i a ⟨a,l,by omega,by omega⟩
  have lower : i<q := by by_cases z : i=q;subst q;omega;omega
  have runs (j : Nat) (hj : i≤j) (hj' : j≤q) :
      Pos B (j+1) (iter (T (D h)) (j+1) x) (-1-(v j:Int)) := by
    induction hj with
    | refl => rwa [st]
    | @step j hj ih =>
      have u := lt j hj hj'
      have m := move hh hb (by omega) (ih (by omega)) (by omega) (by omega)
      have c := mirrorStep (i:=j) (y:=-1-(v j:Int)) hh hb (by omega) (by omega)
      rw [show (-1-(-1-(v j:Int))).toNat=v j by omega] at c
      have := safe j hj (by omega)
      have := f j hj
      rw [show update (K h) 1 (B-1-(j+1)) (-1-(v j:Int))= -1-(v (j+1):Int) by omega] at m
      rw [iter_succ']
      exact m
  have m := runs q lo (by omega)
  have c := fastEnd f (by omega) p (fun z l b => safe z l (by omega)) lo
  have u := lt (q-1) (by omega) (by omega)
  have t := s_le_of_lt_pow h (v (q-1)) (by omega)
  have z := f (q-1) (by omega)
  rw [show q-1+1=q by omega] at z
  unfold F at z
  refine ⟨q,(B:Int)-1-v q,by omega,by omega,by omega,?_,?_⟩
  · unfold Chi Fast at *
    rw [show (B-q)%2=q%2 by omega]
    by_cases h : q%2=0 <;> omega
  unfold Pos at *
  rw [Nat.succ_mul] at m
  omega
end Quaternary.Stride

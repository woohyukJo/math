import Nonary.Control
namespace Nonary

theorem earliest (p : Nat → Prop) (l B : Nat) (ex : ∃ i, l ≤ i ∧ i ≤ B ∧ p i) :
    ∃ i, l ≤ i ∧ i ≤ B ∧ p i ∧ ∀ j, l ≤ j → j < i → ¬p j := by
  classical
  induction B with
  | zero =>
    obtain ⟨i,h,b,c⟩ := ex
    exact ⟨i,h,b,c,fun j _ _ => by omega⟩
  | succ B ih =>
    by_cases e : ∃ i, l ≤ i ∧ i ≤ B ∧ p i
    · obtain ⟨i,h,b,c,d⟩ := ih e
      exact ⟨i,h,by omega,c,d⟩
    obtain ⟨i,h,b,c⟩ := ex
    exact ⟨i,h,b,c,fun j u v w => e ⟨j,u,by omega,w⟩⟩

theorem travel {h p l t : Nat} {b : Int} (hh : 800 ≤ h) (hp : (s p:Int) + b = 2)
    (hb : b ≤ 1) (hl : l ≤ t) (ht : t ≤ 9^h) (v : Nat → Int)
    (step : ∀ i, l ≤ i → i < t → 0 ≤ v i ∧ v i < (9^h : Nat) ∧
      v (i+1) = (F (v i).toNat:Int)+b-s i) :
    Reaches (drift h) (row h p l (mirror h (v l))) (row h p t (mirror h (v t))) ∧
    v t ≤ v l + ((8*h+1)*t : Nat) := by
  induction hl with
  | refl => exact ⟨reaches_refl _ _,by omega⟩
  | @step i hl ih =>
    change l ≤ i at hl
    obtain ⟨a,u,e⟩ := step i hl (by omega)
    obtain ⟨r,bound⟩ := ih (by omega) (fun j hj hj' => step j hj (by omega))
    have d := s_le_of_lt_pow h (v i).toNat (by omega)
    rw [Nat.succ_eq_add_one,e,Nat.mul_succ]
    exact ⟨reaches_trans r ⟨1,rowMirror hh hp ht a u⟩, by unfold F; omega⟩

theorem activeExit {h l x : Nat} (hh : 800 ≤ h) (hl : l ≤ x) (startOk : l ≤ 2 ∨ Aligned l x) (hx : x < 9^h) :
    ∃ t w : Nat, l < t ∧ t ≤ 9^h ∧ 9^h ≤ w ∧ w ≤ 9^h+8*h ∧
      9^h ≤ x+(8*h+1)*t ∧
      Reaches (drift h) (row h 9 l (mirror h x)) (row h 9 t (mirror h w)) := by
  let v := path l x
  have f : Follows v l := by intro i hi; unfold v; rw [path,if_neg (by omega)]
  have start : v l = x := pathStart _ _
  obtain ⟨i,a,d,c,safe⟩ := returnTheorem (d := 1) (m := h) (by decide)
    l f (by rw [start];exact startOk) (by omega) (by omega)
  obtain ⟨t,g,b,e,lt⟩ := earliest (fun j => 9^h ≤ v j) l i ⟨i,a,by omega,by omega⟩
  have r : l<t := by by_cases q : l=t; subst t; omega; omega
  have m := travel (p := 9) (b := 1) hh activePrefix (by decide) g (by omega : t ≤ 9^h)
    (fun j => (v j:Int)) (by
      intro j h1 h2
      have h3 := lt j h1 h2
      have h4 := f j h1
      have h5 := safe j h1 (by omega)
      simp only [show (v j:Int).toNat=v j by omega]
      omega)
  dsimp only at m
  rw [start] at m
  have u := lt (t-1) (by omega) (by omega)
  have q := s_le_of_lt_pow h (v (t-1)) (by omega)
  have z := f (t-1) (by omega)
  rw [show t-1+1=t by omega] at z
  unfold F at z
  exact ⟨t,v t,r,by omega,e,by omega,by omega,m.1⟩

end Nonary

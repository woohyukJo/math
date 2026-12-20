import ZeroCycle.Short.Control
namespace ZeroCycle.Short.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b
theorem earliest (p : Nat → Prop) (l B : Nat) (ex : ∃ i, l ≤ i ∧ i ≤ B ∧ p i) :
    ∃ i, l ≤ i ∧ i ≤ B ∧ p i ∧ ∀ j, l ≤ j → j < i → ¬p j := by
  classical
  induction B with
  | zero =>
    obtain ⟨i,h,u,c⟩ := ex
    exact ⟨i,h,u,c,fun j _ _ => by omega⟩
  | succ B ih =>
    by_cases e : ∃ i, l ≤ i ∧ i ≤ B ∧ p i
    · obtain ⟨i,h,u,c,d⟩ := ih e
      exact ⟨i,h,by omega,c,d⟩
    obtain ⟨i,h,u,c⟩ := ex
    exact ⟨i,h,u,c,fun j u v w => e ⟨j,u,by omega,w⟩⟩

theorem travel {h p l t : Nat} {a : Int} (hh : D*h+2≤b^h) (hp : (R.s p:Int) + a = 2)
    (hb : a ≤ 1) (hl : l ≤ t) (ht : t ≤ b^h) (v : Nat → Int)
    (step : ∀ i, l ≤ i → i < t → 0 ≤ v i ∧ v i < (b^h : Nat) ∧
      v (i+1) = (R.F (v i).toNat:Int)+a-R.s i) :
    R.Reaches (R.drift h) (R.row h p l (R.mirror h (v l))) (R.row h p t (R.mirror h (v t))) ∧
    v t ≤ v l + ((D*h+1)*t : Nat) := by
  induction hl with
  | refl => exact ⟨R.reachRefl _ _,by omega⟩
  | @step i hl ih =>
    change l ≤ i at hl
    obtain ⟨a,u,e⟩ := step i hl (by omega)
    obtain ⟨r,bound⟩ := ih (by omega) (fun j hj hj' => step j hj (by omega))
    have d := R.lowDigits h (v i).toNat (by omega)
    rw [Nat.succ_eq_add_one,e,Nat.mul_succ]
    exact ⟨R.reachTrans r ⟨1,R.rowMirror hh hp ht a u⟩, by unfold F; omega⟩

theorem activeExit {h l x : Nat} (hh : D*h+2≤b^h) (phase : R.EqD x l) (hl : l ≤ x) (hx : x < b^h) :
    ∃ t w : Nat, l < t ∧ t ≤ b^h ∧ b^h ≤ w ∧ w ≤ b^h+D*h ∧
      b^h ≤ x+(D*h+1)*t ∧
      R.Reaches (R.drift h) (R.row h b l (R.mirror h x)) (R.row h b t (R.mirror h w)) := by
  let v := R.path l x
  have f : R.Follows v l := by intro i hi; unfold v; rw [path,if_neg (by omega)]
  have start : v l = x := R.pathStart _ _
  obtain ⟨i,a,d,c,safe⟩ := R.alignedReturn (d := 1) (m := h) R.dPos
    f l (by omega) (by rwa [start]) (by omega) (by omega)
  obtain ⟨t,g,u0,e,lt⟩ := earliest (fun j => b^h ≤ v j) l i ⟨i,a,by omega,by omega⟩
  have r : l<t := by by_cases q : l=t; subst t; omega; omega
  have m := R.travel (p := b) (a := 1) hh R.activePrefix (by decide) g (by omega : t ≤ b^h)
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
  have q := R.lowDigits h (v (t-1)) (by omega)
  have z := f (t-1) (by omega)
  rw [show t-1+1=t by omega] at z
  unfold F at z
  exact ⟨t,v t,r,by omega,e,by omega,by omega,m.1⟩

end ZeroCycle.Short.Radix

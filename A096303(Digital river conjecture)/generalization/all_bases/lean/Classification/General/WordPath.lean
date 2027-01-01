import Classification.General.WordStep

/-! Any successful calculation gives a chain of exact local
inequalities. Adjacent chains may meet by a one-sided inequality at
their common clock, provided the residue agrees there. -/
namespace Classification.General.LowerWord
open ExitEval

def Chain (J : Job) (limit l h start goal : Nat) : Prop :=
  l ≤ h ∧ ∃ v : Nat → Nat, start ≤ v l ∧ v l%(J.b-1)=start%(J.b-1) ∧
    v h = goal ∧ ∀ t, l ≤ t → t < h → v t < limit ∧ Step J t (v t) (v (t+1))

variable {J : Job} {n l m h t v start goal joint limit bound : Nat}

theorem sound (mem : J ∈ roster) (room : limit ≤ J.b^5) (time : t+n ≤ J.b^4)
    (small : goal < J.b^5)
    (pass : let z := walk J.b J.a J.clearance J.allowance J.delay limit n t v
            z ≤ goal ∧ z%(J.b-1)=goal%(J.b-1)) :
    Chain J limit t (t+n) v goal := by
  have hb := base mem
  induction n generalizing t v with
  | zero =>
    simp only [walk] at pass
    exact ⟨Nat.le_refl _,fun _ => goal,pass.1,pass.2.symm,rfl,by intros; omega⟩
  | succ n ih =>
    let H := gate J.b J.clearance J.allowance J.delay t
    let a := raiseTo (J.b-1) H v
    have spec : H ≤ a ∧ v ≤ a ∧ a%(J.b-1)=v%(J.b-1) := raise_spec (by omega)
    simp only [walk] at pass
    split at pass
    · rename_i safe
      change a < limit at safe
      obtain ⟨_,w,enter,align,last,steps⟩ := ih (t:=t+1) (v:=next J.b J.a t a) (by omega) pass
      have step := (make_step mem (by omega : t < J.b^4) spec.1
        (Nat.lt_of_lt_of_le safe room)).weaken enter align
      rw [show t+n.succ=t+1+n by omega]
      refine ⟨by omega,fun i => if i=t then a else w i,by simpa using spec.2.1,
        by simpa using spec.2.2,by simpa only [if_neg (by omega : t+1+n ≠ t)] using last,?_⟩
      intro i low top
      simp only [if_neg (by omega : i+1 ≠ t)]
      split
      · rename_i first
        subst i
        exact ⟨safe,step⟩
      exact steps i (by omega) top
    omega

theorem accepted (mem : J ∈ roster) (room : limit ≤ J.b^5) (time : t+J.b^3 ≤ J.b^4)
    (ok : accept J limit t start goal = true) : Chain J limit t (t+J.b^3) start goal := by
  obtain ⟨small,pass⟩ := of_decide_eq_true ok
  exact sound mem room time small pass

theorem Chain.relax (p : Chain J limit l h start goal) (le : limit ≤ bound) :
    Chain J bound l h start goal := by
  obtain ⟨o,v,init,mod,last,steps⟩ := p
  refine ⟨o,v,init,mod,last,?_⟩
  intro i li ui
  obtain ⟨fit,move⟩ := steps i li ui
  exact ⟨Nat.lt_of_lt_of_le fit le,move⟩

theorem Chain.append (p : Chain J limit l m start joint)
    (q : Chain J limit m h joint goal) : Chain J limit l h start goal := by
  obtain ⟨o,x,init,mod,last,steps⟩ := p
  obtain ⟨o',y,init',mod',last',steps'⟩ := q
  subst joint
  let v (i : Nat) := if i < m then x i else y i
  have left : x l ≤ v l ∧ v l%(J.b-1)=x l%(J.b-1) := by
    unfold v
    split
    · exact ⟨Nat.le_refl _,rfl⟩
    rw [show l=m by omega]
    exact ⟨init',mod'⟩
  refine ⟨by omega,v,Nat.le_trans init left.1,left.2.trans mod,
    by unfold v; rwa [if_neg (by omega : ¬h<m)],?_⟩
  intro t lt ht
  unfold v
  by_cases early : t < m
  · rw [if_pos early]
    obtain ⟨fit,step⟩ := steps t lt early
    refine ⟨fit,?_⟩
    split
    · exact step
    rw [show m=t+1 by omega] at init' mod'
    exact step.weaken init' mod'
  rw [if_neg early,if_neg (by omega : ¬t+1<m)]
  exact steps' t (by omega) ht

end Classification.General.LowerWord

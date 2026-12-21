import Classification.OctalCellMeta
import Classification.OctalRestart

namespace Classification.Octal.Cell
variable {a x y z k j : Nat}

theorem shapeSpec (hx : x<4096) :
    x+O.s x≤ceiling true x ∧ x+O.s x≤ceiling false x ∧
    ceiling false x%7=2*x%7 ∧ ceiling true (x-1)≤ceiling true x ∧
    (7≤x → ceiling false (x-7)≤ceiling false x) := by
  have g := List.all_eq_true.mp shapeAll x (List.mem_range.mpr hx)
  simp only [shape,Bool.and_eq_true,decide_eq_true_eq] at g
  rw [digEq x (by omega)]
  exact ⟨g.1.1.1.1,g.1.1.1.2,g.1.1.2,g.1.2,g.2⟩

theorem majorant (free : Bool) (le : x≤y) (lim : y<4096) (eq : free=false → x%7=y%7) :
    x+O.s x≤ceiling free y := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    by_cases e : x=y
    · subst y
      have h := shapeSpec lim
      cases free
      · exact h.2.1
      exact h.1
    cases free with
    | true =>
      exact Nat.le_trans (ih (y-1) (by omega) (by omega) (by omega) (by intro;contradiction))
        (shapeSpec lim).2.2.2.1
    | false =>
      have := eq rfl
      exact Nat.le_trans (ih (y-7) (by omega) (by omega) (by omega) (by intro;omega))
        ((shapeSpec lim).2.2.2.2 (by omega))

theorem costSpec (ha : a=1 ∨ a=2) (hk : k<88) :
    half a k*6^(a+42)*5^k≤5000*5^(a+42)*6^k ∧ (74≤k → goal≤half a k) := by
  have s : costs a=true := by
    rcases ha with rfl|rfl
    · exact metaCheck.1
    exact metaCheck.2.1
  simp only [costs,List.all_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq] at s
  exact s _ hk

theorem scheduleSpec (ha : a=1 ∨ a=2) (hj : j<127) :
    credit a j≤credit a (j+1) ∧ (credit a j<goal → 6≤top a j ∧ top a j<4096) := by
  have s : sorted a=true := by
    rcases ha with rfl|rfl
    · exact metaCheck.2.2.1
    exact metaCheck.2.2.2.1
  simp only [sorted,List.all_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq] at s
  exact s _ hj

theorem creditMono (ha : a=1 ∨ a=2) (le : x≤y) (hi : y≤127) : credit a x≤credit a y := by
  induction y with
  | zero => rw [show x=0 by omega];exact Nat.le_refl _
  | succ y ih =>
    by_cases eq : x=y+1
    · rw [eq];exact Nat.le_refl _
    exact Nat.le_trans (ih (by omega) (by omega)) (scheduleSpec ha hi).1

theorem bin (_ha : a=1 ∨ a=2) (hx : x<4096) :
    x/scale a≤127 ∧ x≤top a (x/scale a) := by
  unfold top scale
  split <;> omega

theorem feeMono (ha : a=1 ∨ a=2) (le : x≤y) (hy : y<4096) : fee a x≤fee a y := by
  exact creditMono ha (by unfold scale;split <;> omega) (bin ha hy).1

theorem freeEntry (ha : a=1 ∨ a=2) (hx : x≤88) : fee a x=0 := by
  have z : fee a 88=0 := by
    rcases ha with rfl|rfl
    · exact metaCheck.2.2.2.2.2.2.1
    exact metaCheck.2.2.2.2.2.2.2
  have := feeMono ha hx (by decide)
  omega

theorem activeBin (ha : a=1 ∨ a=2) (hx : x<4096) (low : fee a x<goal) :
    ∃ j, j<127 ∧ credit a j=fee a x ∧ credit a j≠credit a (j+1) ∧
      x≤top a j ∧ 6≤top a j ∧ top a j<4096 := by
  have last : credit a 127=goal := by
    rcases ha with rfl|rfl
    · exact metaCheck.2.2.2.2.1
    exact metaCheck.2.2.2.2.2.1
  suffices walk : ∀ n j, j+n=127 → credit a j=fee a x → x≤top a j →
      ∃ t, t<127 ∧ credit a t=fee a x ∧ credit a t≠credit a (t+1) ∧
        x≤top a t ∧ 6≤top a t ∧ top a t<4096 from
    walk (127-x/scale a) (x/scale a) (by have := (bin ha hx).1;omega) rfl (bin ha hx).2
  intro n
  induction n with
  | zero =>
    intro j lim e _
    rw [show j=127 by omega,last] at e
    omega
  | succ n ih =>
    intro j lim e fit
    by_cases g : credit a j=credit a (j+1)
    · exact ih (j+1) (by omega) (g.symm.trans e)
        (by unfold top at fit ⊢;rw [Nat.succ_mul (j+1)];omega)
    exact ⟨j,by omega,e,g,fit,(scheduleSpec ha (by omega : j<127)).2 (by omega)⟩

end Classification.Octal.Cell

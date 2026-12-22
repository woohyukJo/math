import Classification.OctalAdvance
import Classification.OctalReverseCheck

namespace Classification.Octal.Ascend
variable {x v H V L N y : Nat}

theorem capBound (le : x≤v) (lim : v<1024) : x+O.s x≤cap v := by
  have h : O.s x=O.s (x/8)+x%8 := O.s_div _
  have k : O.s v=O.s (v/8)+v%8 := O.s_div _
  have full : x+O.s x≤fullRow (x/8) := by
    unfold fullRow
    rw [← digEq (x/8) (by omega)]
    omega
  have g : O.s x≤22 := by
    have e : O.s x=O.s (x/512)+O.s (x%512) := O.splitDigit x 3
    rw [O.small (x/512) (by change _<8;omega)] at e
    have : O.s (x%512)≤21 := O.lowDigits 3 _ (by change _<512;omega)
    omega
  unfold cap
  rw [← digEq v (by omega)]
  by_cases small : x+O.s x≤v+O.s v
  · exact Nat.le_trans small (Nat.le_max_left _ _)
  have sep : x/8=v/8-1 ∨ x/8=v/8-2 ∨ x/8=v/8-3 := by
    by_cases eq : x/8=v/8
    · rw [eq] at h;omega
    omega
  rcases sep with e|e|e <;> rw [e] at full <;> omega

/-- A word starting at y in reverse time. Its last value may be
    smaller than its first, so it can be repeated at aligned clocks. -/
theorem revSound (small : V<1024) (floor : H≤y) (len : N≤512)
    (check : revCheck H V L N y=true) :
    ∃ f : Nat → Nat, f N=y ∧ (∀ i≤N, H≤f i ∧ f i≤V) ∧
      ∀ i<N, ∀ x≤f (i+1), x+O.s x≤f i+O.s i+L := by
  induction N generalizing y with
  | zero =>
    rw [revCheck] at check
    exact ⟨fun _ => y,rfl,fun _ _ => ⟨floor,of_decide_eq_true check⟩,by intro;omega⟩
  | succ j ih =>
    rw [revCheck,Bool.and_eq_true,decide_eq_true_eq] at check
    obtain ⟨f,e,h,g⟩ := ih (Nat.le_max_left _ _) (by omega) check.2
    let F := fun i => if i≤j then f i else y
    refine ⟨F,by unfold F;rw [if_neg (by omega)],?_,?_⟩
    · intro i _
      unfold F;split
      next l => exact h i l
      exact ⟨floor,check.1⟩
    intro i hi x hx
    rw [show F i=f i by unfold F;rw [if_pos (by omega)]]
    by_cases eq : i=j
    · subst i
      rw [show F (j+1)=y by unfold F;rw [if_neg (by omega)]] at hx
      have := capBound hx (by omega)
      rw [digEq j (by omega)]
      omega
    rw [show F (i+1)=f (i+1) by unfold F;rw [if_pos (by omega)]] at hx
    exact g i (by omega) x hx

theorem cyclic (small : V<1024) (floor : H≤V)
    (check : revCheck H V L 512 V=true) : O.Rev (-(L:Int)) H V false := by
  obtain ⟨f,e,h,g⟩ := revSound small floor (Nat.le_refl _) check
  intro c hc
  refine ⟨fun i => f (i%512),?_⟩
  intro i
  have li : i%512<512 := by omega
  refine ⟨(h _ (Nat.le_of_lt li)).1,(h _ (Nat.le_of_lt li)).2,?_⟩
  intro x hx _
  have upper : x≤f (i%512+1) := by
    by_cases last : i%512+1=512
    · rw [last,e];exact Nat.le_trans hx (h ((i+1)%512) (by omega)).2
    rw [show i%512+1=(i+1)%512 by omega];exact hx
  have t := g _ li x upper
  have dig : O.s i=O.s (i/512)+O.s (i%512) := O.splitDigit i 3
  change ((x+O.s x:Nat):Int)+c≤(f (i%512):Int)+O.s i
  omega

theorem lowBase : O.Rev 0 64 162 false := by
  exact cyclic (by decide) (by decide) groups.2.2.2.2.1

theorem midBase : O.Rev 0 512 740 false := by
  exact cyclic (by decide) (by decide) groups.2.2.2.2.2

end Classification.Octal.Ascend

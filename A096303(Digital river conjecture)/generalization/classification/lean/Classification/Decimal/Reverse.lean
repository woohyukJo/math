import Classification.Decimal.Scale

namespace Classification.Decimal.Ascend

def fullRow (q : Nat) := 10*q+dig q+18

/-- The current position and the three preceding complete rows of ten
    dominate all earlier positions below 2000. -/
def cap (x : Nat) :=
  max (x+dig x) (max (fullRow (x/10-1)) (max (fullRow (x/10-2)) (fullRow (x/10-3))))

def revCheck (H V loss : Nat) : Nat → Nat → Bool
  | 0,y => decide (y≤V)
  | i+1,y => decide (y≤V) && revCheck H V loss i (max H (cap y-(dig i+loss)))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem words :
    revCheck 100 148 2 1000 148=true ∧
    revCheck 100 224 1 1000 224=true ∧
    revCheck 1000 1287 1 1000 1287=true := by decide +kernel

variable {x v H V L N y : Nat}

theorem capBound (le : x≤v) (lim : v<2000) : x+D.s x≤cap v := by
  have h : D.s x=D.s (x/10)+x%10 := D.s_div _
  have k : D.s v=D.s (v/10)+v%10 := D.s_div _
  have full : x+D.s x≤fullRow (x/10) := by
    unfold fullRow
    rw [← digEq (x/10) (by omega)]
    omega
  have g : D.s x≤28 := by
    have e : D.s x=D.s (x/1000)+D.s (x%1000) := D.splitDigit x 3
    rw [D.small (x/1000) (by change _<10;omega)] at e
    have : D.s (x%1000)≤27 := D.lowDigits 3 _ (by change _<1000;omega)
    omega
  unfold cap
  rw [← digEq v (by omega)]
  by_cases small : x+D.s x≤v+D.s v
  · exact Nat.le_trans small (Nat.le_max_left _ _)
  have sep : x/10=v/10-1 ∨ x/10=v/10-2 ∨ x/10=v/10-3 := by
    by_cases eq : x/10=v/10
    · rw [eq] at h;omega
    omega
  rcases sep with e|e|e <;> rw [e] at full <;> omega

/-- A word starting at y in reverse time. Its last value may be
    smaller than its first, so it can be repeated at aligned clocks. -/
theorem revSound (small : V<2000) (floor : H≤y) (len : N≤1000)
    (check : revCheck H V L N y=true) :
    ∃ f : Nat → Nat, f N=y ∧ (∀ i≤N, H≤f i ∧ f i≤V) ∧
      ∀ i<N, ∀ x≤f (i+1), x+D.s x≤f i+D.s i+L := by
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

theorem cyclic (small : V<2000) (floor : H≤V)
    (check : revCheck H V L 1000 V=true) : D.Rev (-(L:Int)) H V false := by
  obtain ⟨f,e,h,g⟩ := revSound small floor (Nat.le_refl _) check
  intro c hc
  refine ⟨fun i => f (i%1000),?_⟩
  intro i
  have li : i%1000<1000 := by omega
  refine ⟨(h _ (Nat.le_of_lt li)).1,(h _ (Nat.le_of_lt li)).2,?_⟩
  intro x hx _
  have upper : x≤f (i%1000+1) := by
    by_cases last : i%1000+1=1000
    · rw [last,e];exact Nat.le_trans hx (h ((i+1)%1000) (by omega)).2
    rw [show i%1000+1=(i+1)%1000 by omega];exact hx
  have t := g _ li x upper
  have digitEq : D.s i=D.s (i/1000)+D.s (i%1000) := D.splitDigit i 3
  change ((x+D.s x:Nat):Int)+c≤(f (i%1000):Int)+D.s i
  omega

theorem low : D.Rev (-2) 100 148 false :=
  cyclic (by decide) (by decide) words.1

theorem medium : D.Rev (-1) 100 224 false :=
  cyclic (by decide) (by decide) words.2.1

theorem upper : D.Rev (-1) 1000 1287 false :=
  cyclic (by decide) (by decide) words.2.2

end Classification.Decimal.Ascend

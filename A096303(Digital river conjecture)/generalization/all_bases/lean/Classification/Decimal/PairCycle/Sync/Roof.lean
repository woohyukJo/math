import Classification.Decimal.PairCycle.Sort.Result
namespace Classification.Decimal.PairCycle.Sync

open Ascend (fullRow)

def roof (x : Nat) :=
  max (x+dig x) (max (fullRow (x/10-1)) (max (fullRow (x/10-2)) (max (fullRow (x/10-3)) (fullRow (x/10-4)))))

theorem roofBound {x v : Nat} (le : x≤v) (lim : v<20000) : x+D.s x≤roof v := by
  have h : D.s x=D.s (x/10)+x%10 := D.s_div _
  have k : D.s v=D.s (v/10)+v%10 := D.s_div _
  have full : x+D.s x≤fullRow (x/10) := by
    unfold fullRow
    rw [← digEq (x/10) (by omega)]
    omega
  have g : D.s x≤37 := by
    have e : D.s x=D.s (x/10000)+D.s (x%10000) := D.splitDigit x 4
    rw [D.small (x/10000) (by change _<10;omega)] at e
    have : D.s (x%10000)≤36 := D.lowDigits 4 _ (by change _<10000;omega)
    omega
  unfold roof
  rw [← digEq v (by omega)]
  by_cases small : x+D.s x≤v+D.s v
  · exact Nat.le_trans small (Nat.le_max_left _ _)
  have sep : x/10=v/10-1 ∨ x/10=v/10-2 ∨ x/10=v/10-3 ∨ x/10=v/10-4 := by
    by_cases eq : x/10=v/10
    · rw [eq] at h;omega
    omega
  rcases sep with e|e|e|e <;> rw [e] at full <;> omega

/-- Check a reverse word with a nonnegative extra coefficient L. -/
private def test (H V L : Nat) : Nat → Nat → Bool
  | 0,y => decide (y≤V)
  | i+1,y => decide (y≤V) && test H V L i (max H (roof y+L-dig i))

variable {H V L N y : Nat}

/-- A word starting at y in reverse time. Its last value may be
    smaller than its first, so it can be repeated at aligned clocks. -/
private theorem revSound (small : V<20000) (floor : H≤y) (len : N≤10000)
    (check : test H V L N y=true) :
    ∃ f : Nat → Nat, f N=y ∧ (∀ i≤N, H≤f i ∧ f i≤V) ∧
      ∀ i<N, ∀ x≤f (i+1), x+D.s x+L≤f i+D.s i := by
  induction N generalizing y with
  | zero =>
    rw [test] at check
    exact ⟨fun _ => y,rfl,fun _ _ => ⟨floor,of_decide_eq_true check⟩,by intro;omega⟩
  | succ j ih =>
    rw [test,Bool.and_eq_true,decide_eq_true_eq] at check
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
      have := roofBound hx (by omega)
      rw [digEq j (by omega)]
      omega
    rw [show F (i+1)=f (i+1) by unfold F;rw [if_pos (by omega)]] at hx
    exact g i (by omega) x hx

private theorem cyclic (small : V<20000) (floor : H≤V)
    (check : test H V L 10000 V=true) : D.Rev (L:Int) H V false := by
  obtain ⟨f,e,h,g⟩ := revSound small floor (Nat.le_refl _) check
  intro c hc
  refine ⟨fun i => f (i%10000),?_⟩
  intro i
  have li : i%10000<10000 := by omega
  refine ⟨(h _ (Nat.le_of_lt li)).1,(h _ (Nat.le_of_lt li)).2,?_⟩
  intro x hx _
  have upper : x≤f (i%10000+1) := by
    by_cases last : i%10000+1=10000
    · rw [last,e];exact Nat.le_trans hx (h ((i+1)%10000) (by omega)).2
    rw [show i%10000+1=(i+1)%10000 by omega];exact hx
  have t := g _ li x upper
  have digitEq : D.s i=D.s (i/10000)+D.s (i%10000) := D.splitDigit i 4
  change ((x+D.s x:Nat):Int)+c≤(f (i%10000):Int)+D.s i
  omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem seedRev : D.Rev 1 10100 13526 false :=
  cyclic (L:=1) (by decide) (by decide) (by decide +kernel)

theorem initialRev : D.Rev 1 10100 (10^5) false :=
  D.revMono seedRev (by decide) (by decide) (by decide)

end Classification.Decimal.PairCycle.Sync

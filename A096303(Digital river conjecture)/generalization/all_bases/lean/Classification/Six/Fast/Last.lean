import Classification.Six.Fast.Below

namespace Classification.Six.Fast

/-- Check the exact number of transitions, including nonnegativity
    of each output and strictness of every pre-terminal input. -/
private def runLast : Nat → Nat → Nat → Nat → Bool
  | 0,_,x,y => x==y
  | n+1,i,x,y =>
    let credit := x+dig x+4
    decide (x<2592) && decide (dig i≤credit) &&
      runLast n (i+1) (credit-dig i) y

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem lastChecks : (List.range 12).all (fun k =>
    runLast 417 2 (5*k+2) 2592 && runLast 425 2 (5*k+1) 2598)=true := by
  decide +kernel

private theorem runLastSound {i x n j y : Nat} (time : i+n=j) (lim : j<432)
    (g : runLast n i x y=true) : Below 4 2592 i x j y := by
  induction n generalizing i x with
  | zero =>
    rw [runLast,beq_iff_eq] at g
    rw [Nat.add_zero] at time
    rw [g,time]
    exact .refl _ _
  | succ n ih =>
    simp only [runLast,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨⟨low,ok⟩,next⟩ := g
    refine .step low ?_ (ih (by omega) next)
    rw [digEq i (by omega),digEq x (by omega)]
    omega

theorem last {x : Nat} (small : x≤60) (tag : Tagged 2 4 0 2 x) :
    (x%5=2 ∧ Below 4 2592 2 x 419 2592) ∨
    (x%5=1 ∧ Below 4 2592 2 x 427 2598) := by
  have residues : x%5=2 ∨ x%5=1 := by
    unfold Tagged phase side at tag
    rw [if_pos (by decide : 2%2=0)] at tag
    omega
  have test := List.all_eq_true.mp lastChecks (x/5) (List.mem_range.mpr (by omega))
  rw [Bool.and_eq_true] at test
  rcases residues with r|r
  · have t := test.1
    rw [show 5*(x/5)+2=x by omega] at t
    exact .inl ⟨r,runLastSound (by decide) (by decide) t⟩
  have t := test.2
  rw [show 5*(x/5)+1=x by omega] at t
  exact .inr ⟨r,runLastSound (by decide) (by decide) t⟩

end Classification.Six.Fast

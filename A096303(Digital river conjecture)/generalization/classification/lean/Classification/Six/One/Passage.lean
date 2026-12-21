import Classification.Six.One.State

namespace Classification.Six.One
open Octal.Grid
open Octal.Cell (total)
open Cell (clk wt mass unit skip sumSkip sumSide Good goodMass)
variable {c h i j x y M N : Nat}

theorem ledger (data : DataOK) (hc : c≤4) (lim : N≤6^h)
    (small : x<1296*M) (time : j≤6^h)
    (tag : Mark c i x) (path : Route c i x j y) :
    ∃ f : Nat → Nat, total f N≤10004*span (clk h c) i j ∧
      ∀ A, M≤A → A<N → Good A → State h c A j y (f A) := by
  induction path with
  | start =>
    have z (t : Nat) : total (fun _ => 0) t=0 := by induction t <;> simp_all only [total,Nat.add_zero]
    refine ⟨fun _ => 0,by rw [z];omega,fun A l _ _ => .inl (by omega)⟩
  | @step t v w past step ih =>
    obtain ⟨f,b,g⟩ := ih (by omega)
    let next := fun A => f A+Cell.side h c t v A+Cell.side h c t w A+skip h c t v w A
    refine ⟨next,?_,?_⟩
    · have := sumSide h c t v N
      have := sumSide h c t w N
      have := sumSkip hc lim (show w+R.s t≤v+R.s v+c from Nat.le_of_eq step)
      unfold next
      rw [Octal.Cell.add,Octal.Cell.add,Octal.Cell.add,join _ past.time (Nat.le_succ _)]
      rw [show span (clk h c) t (t+1)=clk h c t by rw [span,total];omega]
      omega
    intro A lo lt good
    exact update data hc good (R.lowDigits h t time) (R.lowDigits h A (by change A<6^h;omega))
      (g A lo lt good) step ((Route.step past step).mark tag)

/-- Only the steps from i to j pay for the cells from M to N.
    Both ends are allowed to lie strictly inside the ambient word. -/
theorem passage (data : DataOK) (hc : c≤4) (lim : N≤6^h)
    (small : x<1296*M) (time : j≤6^h) (top : 1296*N≤y)
    (tag : Mark c i x) (path : Route c i x j y) :
    target*5^(4-c)*span (mass h) M N≤10004*4^(4-c)*span (wt h) i j := by
  obtain ⟨f,b,g⟩ := ledger data hc lim small time tag path
  have e : span (clk h c) i j=4^(4-c)*span (wt h) i j := spanMul _ _ _ _
  rw [e,← Nat.mul_assoc 10004] at b
  apply Nat.le_trans _ (Nat.le_trans (spanTotal f M N) b)
  rw [← spanMul]
  apply spanMono
  intro A lo lt
  by_cases good : Good A
  · rw [goodMass good,Nat.mul_assoc,← unit]
    rcases g A lo lt good with left|paid|⟨inside,_⟩
    · omega
    · exact paid
    omega
  rw [mass,if_neg good,Nat.mul_zero];omega

end Classification.Six.One

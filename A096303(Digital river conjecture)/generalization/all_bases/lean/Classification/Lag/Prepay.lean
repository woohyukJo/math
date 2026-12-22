import Classification.Lag.Numeric

namespace Classification.Octal.Lag
open Cell Grid Envelope

private theorem single (M U N : Nat) : total (fun A => if A=M then U else 0) N≤U := by
  induction N with
  | zero => simp [total]
  | succ n ih =>
    rw [total]
    split
    next eq =>
      have t : total (fun A => if A=M then U else 0) n=total (fun A => if A=M then U else 0) 0 := by
        apply Cell.truncate (Nat.zero_le _)
        intro i _ hi
        rw [if_neg (by omega)]
      rw [t,total];omega
    omega

/-- Only cell M can require credit at the initial clock. If the
    clock is unaligned, the starting offset in that cell must be zero. -/
private theorem prepaidLedger {h M N i j x y H : Nat}
    (lim : N≤8^h) (small : x≤4096*M+H) (cap : H<4096)
    (enter : 64 ∣ i ∨ x≤4096*M) (time : j≤8^h)
    (tag : Tagged 2 3 0 i x) (path : Track 3 0 i x j y) :
    ∃ f : Nat → Nat, total f N≤10020*span (wt h) i j+fee 2 H*wt h M ∧
      ∀ A, M≤A → A<N → Good A → State h 2 A j y (f A) := by
  have data : DataOK 2 := certified (.inr rfl)
  induction path with
  | start =>
    let f := fun A => if A=M then fee 2 H*wt h M else 0
    refine ⟨f,Nat.le_trans (single _ _ _) (Nat.le_add_left _ _),?_⟩
    intro A lo _ _
    by_cases below : x<4096*A
    · exact .inl below
    have eq : A=M := by omega
    subst A
    refine .inr (.inr ⟨by omega,?_⟩)
    unfold f;rw [if_pos rfl]
    rcases enter with aligned|left
    · apply restartWord data (by omega) (Nat.mod_eq_zero_of_dvd aligned)
      · rw [Nat.add_sub_of_le (by omega : 4096*M≤x)]
        exact tag
      exact Nat.mul_le_mul_right _ (feeMono data.base (by omega) cap)
    exact smallStart data (by omega)
  | @step t v w past step phase ih =>
    obtain ⟨f,b,g⟩ := ih (by omega)
    let next := fun A => f A+side h t v A+side h t w A+skip h t v w A
    refine ⟨next,?_,?_⟩
    · have := sumSide h t v N
      have := sumSide h t w N
      have := sumSkip data.base lim (show w+O.s t≤v+O.s v+(2+1) from step)
      unfold next
      rw [Cell.add,Cell.add,Cell.add,join _ past.time (Nat.le_succ _)]
      rw [show span (wt h) t (t+1)=wt h t by rw [span,total];omega]
      omega
    intro A lo lt good
    exact update data good (O.lowDigits h t time) (O.lowDigits h A (by change A<8^h;omega))
      (g A lo lt good) step phase ((Track.step past step phase).tagged tag)

theorem prepaid {h M N i j x y H : Nat} (lim : N≤8^h)
    (small : x≤4096*M+H) (cap : H<4096) (enter : 64 ∣ i ∨ x≤4096*M)
    (time : j≤8^h) (top : 4096*N≤y)
    (tag : Tagged 2 3 0 i x) (path : Track 3 0 i x j y) :
    goal*span (mass h) M N≤10020*span (wt h) i j+fee 2 H*wt h M := by
  obtain ⟨f,b,g⟩ := prepaidLedger lim small cap enter time tag path
  apply Nat.le_trans _ (Nat.le_trans (spanTotal f M N) b)
  rw [← spanMul]
  apply spanMono
  intro A lo lt
  by_cases good : Good A
  · rw [goodMass good]
    rcases g A lo lt good with left|paid|⟨inside,_⟩
    · omega
    · exact paid
    omega
  rw [mass,if_neg good,Nat.mul_zero];omega

end Classification.Octal.Lag

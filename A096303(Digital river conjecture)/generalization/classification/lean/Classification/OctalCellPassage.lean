import Classification.OctalCellSum
namespace Classification.Octal.Cell
open Envelope

variable {a h i j x y M N : Nat}

theorem account (data : DataOK a) (range : M≤N) (lim : N≤8^h)
    (small : x<4096*M) (time : j≤8^h)
    (tag : Tagged a (a+1) 0 i x) (path : Track (a+1) 0 i x j y) :
    ∃ f : Nat → Nat, total f N≤goal*total (wt h) M+10020*total (wt h) j ∧
      ∀ A<N, Good A → State h a A j y (f A) := by
  induction path with
  | start =>
    let f := fun A => if A<M then goal*wt h A else 0
    refine ⟨f,?_,?_⟩
    · have same : total f N=total f M := by
        apply Cell.truncate range
        intro n l _;unfold f;rw [if_neg (by omega)]
      have le : total f M≤total (fun A => goal*wt h A) M := by
        apply Cell.mono
        intro t lt
        unfold f;rw [if_pos lt];omega
      rw [Cell.times] at le
      omega
    intro A _ _
    by_cases low : A<M
    · right;left;unfold f;rw [if_pos low];omega
    exact .inl (by omega)
  | @step t v w past step phase ih =>
    obtain ⟨f,b,g⟩ := ih (by omega)
    let next := fun A => f A+side h t v A+side h t w A+skip h t v w A
    refine ⟨next,?_,?_⟩
    · have s := sumSide h t v N
      have u := sumSide h t w N
      have z := sumSkip data.base lim (show w+O.s t≤v+O.s v+(a+1) from step)
      unfold next
      rw [Cell.add,Cell.add,Cell.add,show total (wt h) (t+1)=total (wt h) t+wt h t from rfl]
      omega
    intro A lt good
    exact update data good (O.lowDigits h t time) (O.lowDigits h A (by change A<8^h;omega))
      (g A lt good) step phase ((Track.step past step phase).tagged tag)

theorem passage (ha : a=1 ∨ a=2) (range : M≤N) (lim : N≤8^h)
    (small : x<4096*M) (time : j≤8^h) (top : 4096*N≤y)
    (tag : Tagged a (a+1) 0 i x) (path : Track (a+1) 0 i x j y) :
    goal*total (mass h) N≤goal*total (wt h) M+10020*total (wt h) j := by
  obtain ⟨f,b,g⟩ := account (certified ha) range lim small time tag path
  apply Nat.le_trans _ b
  rw [← Cell.times]
  apply Cell.mono
  intro A lt
  by_cases good : Good A
  · rw [goodMass good]
    rcases g A lt good with low|paid|⟨inside,_⟩
    · omega
    · exact paid
    omega
  rw [mass,if_neg good,Nat.mul_zero];omega

end Classification.Octal.Cell

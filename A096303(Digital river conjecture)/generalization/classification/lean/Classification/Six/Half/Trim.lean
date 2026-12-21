import Classification.Six.Half.Pair
import Classification.Six.Fast.Launch

namespace Classification.Six.Half
open Fast

variable {h n c a I i j x y : Nat}

/-- Stop at the first hit, retaining the entry ceiling for the next word. -/
theorem trim (p : Path c i x j y) (start : x<6^h) (hit : 6^h≤y) :
    ∃ t v, t<j ∧ v≤5*h+c ∧ Path c i x (t+1) (6^h+v) ∧
      Below c (6^h) i x (t+1) (6^h+v) := by
  induction p with
  | refl => omega
  | @step i x z j y eq tail ih =>
    by_cases top : 6^h≤z
    · have sz : R.s x≤5*h := R.lowDigits _ _ start
      have := tail.order
      refine ⟨i,z-6^h,by omega,by omega,?_⟩
      rw [Nat.add_sub_of_le top]
      exact ⟨.step eq (.refl _ _),.step start eq (.refl _ _)⟩
    obtain ⟨t,v,lo,le,r,s⟩ := ih (by omega) hit
    exact ⟨t,v,lo,le,.step eq r,.step start eq s⟩

theorem pushClock (p : Below c (6^h) i x j y)
    (pay : ∀ t<j, R.s (I+t)+c=R.s t+a) :
    Below a (6^h) (I+i) x (I+j) y := by
  have order {u v w z} (q : Below c (6^h) u v w z) : u≤w := by
    induction q <;> omega
  induction p with
  | refl => exact .refl _ _
  | @step i x v j y low eq r ih =>
    have := pay i (order r)
    exact .step (z:=v) low (by omega) (ih pay)

end Classification.Six.Half

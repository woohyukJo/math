import Classification.OctalNoMiddle

namespace Classification.Octal.Grid
open Envelope Cell

/-- The weight of a half-open interval, with zero for reversed ends. -/
def span (f : Nat → Nat) (i j : Nat) := total f j-total f i

variable {a h i j k x y M N : Nat} {f g : Nat → Nat}

theorem contained (f : Nat → Nat) (left : i≤j) (right : M≤N) :
    span f j M≤span f i N := by
  have := extendTotal f left
  have := extendTotal f right
  unfold span;omega

theorem join (f : Nat → Nat) (l : i≤j) (u : j≤k) :
    span f i k=span f i j+span f j k := by
  have := extendTotal f l
  have := extendTotal f u
  unfold span;omega

theorem spanMono (le : ∀ t, i≤t → t<j → f t≤g t) : span f i j≤span g i j := by
  induction j with
  | zero => simp [span,total]
  | succ j ih =>
    by_cases h : i≤j
    · rw [join f h (Nat.le_succ _),join g h (Nat.le_succ _)]
      have l := ih (fun t ht lt => le t ht (by omega))
      have e (v : Nat → Nat) : span v j (j+1)=v j := by rw [span,total];omega
      rw [e,e]
      exact Nat.add_le_add l (le j h (by omega))
    have := extendTotal f (show j+1≤i by omega)
    unfold span;omega

theorem spanMul (f : Nat → Nat) (v i j : Nat) :
    span (fun t => v*f t) i j=v*span f i j := by
  rw [span,span,times,times,Nat.mul_sub]

theorem spanTotal (f : Nat → Nat) (i j : Nat) :
    span f i j≤total f j := Nat.sub_le _ _

theorem shift (f : Nat → Nat) (b i j : Nat) :
    span f (b+i) (b+j)=span (fun x => f (b+x)) i j := by
  have e (t : Nat) : total f (b+t)=total f b+total (fun x => f (b+x)) t := by
    induction t with
    | zero => simp only [Nat.add_zero,total]
    | succ t ih => rw [← Nat.add_assoc,total,ih,total,Nat.add_assoc]
  rw [span,e,e,span,Nat.add_sub_add_left]

theorem ledger (data : DataOK a) (lim : N≤8^h)
    (small : x<4096*M) (time : j≤8^h)
    (tag : Tagged a (a+1) 0 i x) (path : Track (a+1) 0 i x j y) :
    ∃ f : Nat → Nat, total f N≤10020*span (wt h) i j ∧
      ∀ A, M≤A → A<N → Good A → State h a A j y (f A) := by
  induction path with
  | start =>
    have z (t : Nat) : total (fun _ => 0) t=0 := by induction t <;> simp_all only [total,Nat.add_zero]
    refine ⟨fun _ => 0,by rw [z];omega,fun A l _ _ => .inl (by omega)⟩
  | @step t v w past step phase ih =>
    obtain ⟨f,b,g⟩ := ih (by omega)
    let next := fun A => f A+side h t v A+side h t w A+skip h t v w A
    refine ⟨next,?_,?_⟩
    · have := sumSide h t v N
      have := sumSide h t w N
      have := sumSkip data.base lim (show w+O.s t≤v+O.s v+(a+1) from step)
      unfold next
      rw [Cell.add,Cell.add,Cell.add,join _ past.time (Nat.le_succ _)]
      rw [show span (wt h) t (t+1)=wt h t by rw [span,total];omega]
      omega
    intro A lo lt good
    exact update data good (O.lowDigits h t time) (O.lowDigits h A (by change A<8^h;omega))
      (g A lo lt good) step phase ((Track.step past step phase).tagged tag)

/-- Only the steps from i to j pay for the cells from M to N.
    Both ends are allowed to lie strictly inside the ambient word. -/
theorem passage (ha : a=1 ∨ a=2) (lim : N≤8^h)
    (small : x<4096*M) (time : j≤8^h) (top : 4096*N≤y)
    (tag : Tagged a (a+1) 0 i x) (path : Track (a+1) 0 i x j y) :
    goal*span (mass h) M N≤10020*span (wt h) i j := by
  obtain ⟨f,b,g⟩ := ledger (certified ha) lim small time tag path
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

end Classification.Octal.Grid

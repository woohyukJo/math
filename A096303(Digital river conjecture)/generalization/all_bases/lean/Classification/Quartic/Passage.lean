import Classification.Quartic.State
namespace Classification.Octal.Quartic
open Grid Envelope
open Cell (Good total)
variable {h i j k x y M N n : Nat}

theorem sumSide (h i x n : Nat) : total (side h i x) n≤5000*wt h i := by
  induction n with
  | zero => simp only [total];omega
  | succ n ih =>
    rw [total,side]
    split
    next eq =>
      have t : total (side h i x) n=total (side h i x) 0 := by
        apply Cell.truncate (Nat.zero_le _)
        intro t _ ht
        rw [side,if_neg (by omega)]
      rw [t,total];omega
    omega

theorem allSkip (lim : n≤8^h)
    (step : y+O.s i≤x+O.s x+4) (gap : 4096*(n+k)≤y) :
    2^k*total (skip h i x y) n≤4*wt h i := by
  induction n generalizing k with
  | zero => rw [total,Nat.mul_zero];omega
  | succ n ih =>
    have prev := ih (k:=k+1) (by omega) (by omega)
    rw [Nat.pow_succ',Nat.mul_assoc] at prev
    have extra : 2^k*skip h i x y n≤2*wt h i := by
      rw [skip]
      split
      next e =>
        by_cases good : Good n
        · rw [goodMass good]
          have := good x e.1
          exact skipRate (O.lowDigits h _ lim) (by omega)
        rw [mass,if_neg good,Nat.mul_zero,Nat.mul_zero];omega
      rw [Nat.mul_zero];omega
    rw [total,Nat.mul_add];omega

theorem sumSkip (lim : n≤8^h)
    (step : y+O.s i≤x+O.s x+4) :
    total (skip h i x y) n≤4*wt h i := by
  let k := min n (y/4096)
  have z : ∀ t, k≤t → t<n → skip h i x y t=0 := by
    intro t l u
    rw [skip,if_neg (by unfold k at *;omega)]
  rw [Cell.truncate (Nat.min_le_left _ _) z]
  have g := allSkip (h:=h) (n:=k) (k:=0) (by unfold k;omega) step (by unfold k;omega)
  rwa [Nat.pow_zero,Nat.one_mul] at g

theorem ledger (data : DataOK) (lim : N≤8^h)
    (small : x<4096*M) (time : j≤8^h)
    (tag : Tagged 2 4 0 i x) (path : Track 4 0 i x j y) :
    ∃ f : Nat → Nat, total f N≤10004*span (wt h) i j ∧
      ∀ A, M≤A → A<N → Good A → State h A j y (f A) := by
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
      have := sumSkip lim (show w+O.s t≤v+O.s v+4 from step)
      unfold next
      rw [Cell.add,Cell.add,Cell.add,join _ past.time (Nat.le_succ _)]
      rw [show span (wt h) t (t+1)=wt h t by rw [span,total];omega]
      omega
    intro A lo lt good
    exact update data good (O.lowDigits h t time) (O.lowDigits h A (by change A<8^h;omega))
      (g A lo lt good) step phase ((Track.step past step phase).tagged tag)

/-- Only the steps from i to j pay for the cells from M to N.
    Both ends are allowed to lie strictly inside the ambient word. -/
theorem passage (data : DataOK) (lim : N≤8^h)
    (small : x<4096*M) (time : j≤8^h) (top : 4096*N≤y)
    (tag : Tagged 2 4 0 i x) (path : Track 4 0 i x j y) :
    goal*span (mass h) M N≤10004*span (wt h) i j := by
  obtain ⟨f,b,g⟩ := ledger data lim small time tag path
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

end Classification.Octal.Quartic

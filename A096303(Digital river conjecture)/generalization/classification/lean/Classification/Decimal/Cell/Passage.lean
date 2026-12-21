import Classification.Decimal.Cell.State
namespace Classification.Decimal.Cell
open Octal.Grid Envelope
open Octal.Cell (total)
variable {c h i j k x y M N n : Nat}

theorem sumSide (h c i x n : Nat) : total (side h c i x) n≤5000*clk h c i := by
  induction n with
  | zero => simp only [total];omega
  | succ n ih =>
    rw [total,side]
    split
    next eq =>
      have t : total (side h c i x) n=total (side h c i x) 0 := by
        apply Octal.Cell.truncate (Nat.zero_le _)
        intro t _ ht
        rw [side,if_neg (by omega)]
      rw [t,total];omega
    omega

theorem allSkip (hc : c≤5) (lim : n≤10^h)
    (step : y+D.s i≤x+D.s x+c) (gap : 10000*(n+k)≤y) :
    2^k*total (skip h c i x y) n≤4*clk h c i := by
  induction n generalizing k with
  | zero => rw [total,Nat.mul_zero];omega
  | succ n ih =>
    have prev := ih (k:=k+1) (by omega) (by omega)
    rw [Nat.pow_succ',Nat.mul_assoc] at prev
    have extra : 2^k*skip h c i x y n≤2*clk h c i := by
      rw [skip]
      split
      next e =>
        by_cases good : Good n
        · rw [goodMass good,← unit]
          have := good x e.1
          exact skipRate hc (D.lowDigits h _ lim) (by omega)
        rw [mass,if_neg good,Nat.mul_zero,Nat.mul_zero,Nat.mul_zero];omega
      rw [Nat.mul_zero];omega
    rw [total,Nat.mul_add];omega

theorem sumSkip (hc : c≤5) (lim : n≤10^h)
    (step : y+D.s i≤x+D.s x+c) :
    total (skip h c i x y) n≤4*clk h c i := by
  let k := min n (y/10000)
  have z : ∀ t, k≤t → t<n → skip h c i x y t=0 := by
    intro t l u
    rw [skip,if_neg (by unfold k at *;omega)]
  rw [Octal.Cell.truncate (Nat.min_le_left _ _) z]
  have g := allSkip (h:=h) (n:=k) (k:=0) hc (by unfold k;omega) step (by unfold k;omega)
  rwa [Nat.pow_zero,Nat.one_mul] at g

theorem ledger (data : DataOK) (hc : c≤5) (lim : N≤10^h)
    (small : x<10000*M) (time : j≤10^h)
    (tag : Tagged c 0 i x) (path : Track c 0 i x j y) :
    ∃ f : Nat → Nat, total f N≤10004*span (clk h c) i j ∧
      ∀ A, M≤A → A<N → Good A → State h c A j y (f A) := by
  induction path with
  | start =>
    have z (t : Nat) : total (fun _ => 0) t=0 := by induction t <;> simp_all only [total,Nat.add_zero]
    refine ⟨fun _ => 0,by rw [z];omega,fun A l _ _ => .inl (by omega)⟩
  | @step t v w past step phase ih =>
    obtain ⟨f,b,g⟩ := ih (by omega)
    let next := fun A => f A+side h c t v A+side h c t w A+skip h c t v w A
    refine ⟨next,?_,?_⟩
    · have := sumSide h c t v N
      have := sumSide h c t w N
      have := sumSkip hc lim (show w+D.s t≤v+D.s v+c from step)
      unfold next
      rw [Octal.Cell.add,Octal.Cell.add,Octal.Cell.add,join _ past.time (Nat.le_succ _)]
      rw [show span (clk h c) t (t+1)=clk h c t by rw [span,total];omega]
      omega
    intro A lo lt good
    exact update data hc good (D.lowDigits h t time) (D.lowDigits h A (by change A<10^h;omega))
      (g A lo lt good) step phase ((Track.step past step phase).tagged tag)

/-- Only the steps from i to j pay for the cells from M to N.
    Both ends are allowed to lie strictly inside the ambient word. -/
theorem passage (data : DataOK) (hc : c≤5) (lim : N≤10^h)
    (small : x<10000*M) (time : j≤10^h) (top : 10000*N≤y)
    (tag : Tagged c 0 i x) (path : Track c 0 i x j y) :
    goal*8^(5-c)*span (mass h) M N≤10004*7^(5-c)*span (wt h) i j := by
  obtain ⟨f,b,g⟩ := ledger data hc lim small time tag path
  have e : span (clk h c) i j=7^(5-c)*span (wt h) i j := spanMul _ _ _ _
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

end Classification.Decimal.Cell

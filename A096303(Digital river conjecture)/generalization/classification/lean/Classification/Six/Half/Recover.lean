import Classification.Six.After

namespace Classification.Six.Half

variable {m c I X x t n V : Nat}

/-- A deficit r at local time t costs at most r+s(r)+t before
    subtracting the fixed gain. This uses no alignment of I or X. -/
private theorem move (gap : 5*m+2+R.s I≤R.s (X-1)+c)
    (time : t<6) (lt : x<X) (room : R.s (X-1-x)+t≤5*m+2) :
    ∃ y, y+R.s (I+t)=x+R.s x+c ∧ x+(5*m+2)≤y+R.s (X-1-x)+t := by
  have cost := R.subadd I t
  rw [R.small t time] at cost
  have d := R.subadd x (X-1-x)
  rw [show x+(X-1-x)=X-1 by omega] at d
  exact ⟨x+R.s x+c-R.s (I+t),by omega,by omega⟩

private def check (m : Nat) : Nat → Nat → Nat → Bool
  | 0,_,_ => false
  | n+1,t,v => decide (roof v+t<5*m+2) ||
    (decide (roof v+t-(5*m+2)≤v) && check m n (t+1) (roof v+t-(5*m+2)))

private theorem smallCheck (hm : 2≤m) (sm : m≤7) : check m 6 0 (cap m)=true := by
  rcases (show m=2 ∨ m=3 ∨ m=4 ∨ m=5 ∨ m=6 ∨ m=7 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem smallDigits (hm : 2≤m) (sm : m≤7) (low : x≤cap m) :
    R.s x+5≤5*m+2 := by
  unfold cap at low
  rw [if_pos (by omega : m≤10)] at low
  by_cases two : m=2
  · rw [if_pos two] at low
    rw [digEq x (by omega)];unfold dig;omega
  rw [if_neg two] at low
  by_cases three : m=3
  · rw [if_pos three] at low
    have : R.s x≤10 := R.lowDigits 2 _ (by change _<36;omega)
    omega
  rw [if_neg three] at low
  have : R.s x≤15 := R.lowDigits 3 _ (by change _<216;omega)
  omega

private theorem short (hm : 2≤m) (sm : m≤7)
    (gap : 5*m+2+R.s I≤R.s (X-1)+c)
    (time : t+n=6) (bound : V≤cap m) (low : X≤x+1+V)
    (ok : check m n t V=true) :
    ∃ j y, j≤6 ∧ X≤y ∧ Path c (I+t) x (I+j) y := by
  induction n generalizing t V x with
  | zero => rw [check] at ok;contradiction
  | succ n ih =>
    by_cases top : X≤x
    · exact ⟨t,x,by omega,top,.refl _ _⟩
    have := smallDigits hm sm (by omega : X-1-x≤cap m)
    obtain ⟨y,eq,gain⟩ := move gap (by omega : t<6) (by omega : x<X) (by omega)
    by_cases done : X≤y
    · exact ⟨t+1,y,by omega,done,.step eq (.refl _ _)⟩
    have lim : V<1296 := by unfold cap at bound;repeat' first | omega | split at bound
    have := roofBound (by omega : X-1-x≤V) lim
    simp only [check,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨le,more⟩ := ok.resolve_left (by omega)
    obtain ⟨j,z,stop,high,p⟩ := ih (x:=y) (by omega : t+1+n=6) (Nat.le_trans le bound)
      (by omega) more
    exact ⟨j,z,stop,high,.step eq p⟩

theorem recover {m c I X x : Nat} (hm : 2≤m) (gap : 5*m+2+R.s I≤R.s (X-1)+c)
    (low : X≤x+1+cap m) : ∃ j y, j≤6 ∧ X≤y ∧ Path c I x (I+j) y := by
  by_cases sm : m≤7
  · exact short hm sm gap (by decide : 0+6=6) (Nat.le_refl _) low (smallCheck hm sm)
  obtain ⟨S,digits,b⟩ := Six.budget (by omega : 8≤m)
  let gain := 5*m-S-5
  suffices go : ∀ n t v, t+n=6 → X≤v+1+cap m → X≤v+n*gain →
      ∃ j y, j≤6 ∧ X≤y ∧ Path c (I+t) v (I+j) y from
    go 6 0 x rfl low (by unfold gain;omega)
  intro n
  induction n with
  | zero =>
    intro t v time _ lim
    rw [Nat.zero_mul] at lim
    exact ⟨t,v,by omega,lim,.refl _ _⟩
  | succ n ih =>
    intro t v time start lim
    by_cases hit : X≤v
    · exact ⟨t,v,by omega,hit,.refl _ _⟩
    have := digits (X-1-v) (by omega)
    obtain ⟨z,eq,rise⟩ := move gap (by omega : t<6) (by omega : v<X) (by omega)
    have step : v+gain≤z := by unfold gain;omega
    rw [Nat.succ_mul] at lim
    obtain ⟨j,y,stop,high,p⟩ := ih (t+1) z (by omega) (by omega) (by omega)
    exact ⟨j,y,stop,high,.step eq p⟩

end Classification.Six.Half

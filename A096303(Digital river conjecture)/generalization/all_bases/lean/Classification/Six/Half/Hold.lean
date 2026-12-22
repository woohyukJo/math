import Classification.Six.After

namespace Classification.Six.Half

variable {m c I X i x : Nat}

/-- Sufficient conditions for holding an attained level until a clock
    boundary. The level need not have the same prefix as the clock. -/
structure Level (m c I X : Nat) : Prop where
  lower : 2≤m
  space : cap m<X
  cost : ∀ t<I, R.s (I-1-t)+R.s t=R.s (I-1)
  entry : ∀ y, X≤y → X+R.s X≤y+R.s y
  fall : R.s (I-1)+2≤R.s X+c+5*m
  stay : R.s (I-1)+1≤R.s (X-1)+c
  gain : 5*m+2+R.s I≤R.s (X-1)+c

theorem hold (l : Level m c I X) (time : i≤I) (hit : X≤x) :
    ∃ y, X≤y+1+cap m ∧ Path c i x I y := by
  obtain ⟨f,g⟩ := control l.lower
  suffices loop : ∀ n t v, t+n=I → X≤v+1+f n →
      ∃ y, X≤y+1+cap m ∧ Path c t v I y from
    loop (I-i) i x (by omega) (by omega)
  intro n
  induction n with
  | zero =>
    intro t v eq low
    rw [Nat.add_zero] at eq
    subst t
    have := g.bound 0
    exact ⟨v,by omega,.refl _ _⟩
  | succ n ih =>
    intro t v eq low
    have clock := l.cost t (by omega)
    rw [show I-1-t=n by omega] at clock
    have enough : X+R.s t≤v+R.s v+c+1+f n := by
      by_cases hi : X≤v
      · have := l.entry v hi
        have := g.fall n
        have := l.fall
        omega
      have d := R.subadd v (X-1-v)
      rw [Nat.add_sub_of_le (by omega : v≤X-1)] at d
      have := g.stay n (X-1-v) (by omega)
      have := l.stay
      omega
    have := l.space
    have := g.bound n
    let z := v+R.s v+c-R.s t
    have step : z+R.s t=v+R.s v+c := by unfold z;omega
    obtain ⟨y,high,p⟩ := ih (t+1) z (by omega) (by omega)
    exact ⟨y,high,.step step p⟩

end Classification.Six.Half

import Classification.Six.Rows.Defs

namespace Classification.Six.Rows

/-- After a level has been reached, bound its deficit by f at the
    remaining clock. The level itself need not be a power of six. -/
theorem retain {h c I X i x : Nat} {f : Nat → Nat} (s : Sort.Scale h f)
    (early : i≤I) (hit : X≤x) (size : 20*h≤X)
    (clock : ∀ u<I, R.s (I-1-u)+R.s u=R.s (I-1))
    (small : R.s (I-1)≤5*h+10) (edge : R.s (I-1)≤R.s (X-1)+c+6) :
    ∃ y, X≤y+6*h+1 ∧ Path c i x I y := by
  suffices loop : ∀ n t v, t+n=I → X≤v+1+f n →
      ∃ y, X≤y+6*h+1 ∧ Path c t v I y from
    loop (I-i) i x (by omega) (by omega)
  intro n
  induction n with
  | zero =>
    intro t v eq low
    rw [Nat.add_zero] at eq
    subst t
    have := s.high 0
    exact ⟨v,by omega,.refl _ _⟩
  | succ n ih =>
    intro t v eq low
    have cost := clock t (by omega)
    rw [show I-1-t=n by omega] at cost
    have enough : X+R.s t≤v+R.s v+c+1+f n := by
      by_cases high : X≤v
      · have := s.low n;omega
      have digits := R.subadd v (X-1-v)
      rw [Nat.add_sub_of_le (by omega : v≤X-1)] at digits
      have := s.next n (X-1-v) (by omega)
      omega
    have := s.high n
    have := s.big
    let z := v+R.s v+c-R.s t
    have step : z+R.s t=v+R.s v+c := by unfold z;omega
    obtain ⟨y,high,p⟩ := ih (t+1) z (by omega) (by omega)
    exact ⟨y,high,.step step p⟩

/-- A second step is needed only if the first output is still below X.
    In that case both steps gain enough to leave at least two units. -/
theorem regain {h c I X x : Nat} {f : Nat → Nat} (s : Sort.Scale h f)
    (size : 20*h≤X) (low : X≤x+6*h+1) (gain : 5*h≤R.s (X-1)+c+15)
    (small : R.s I≤10) :
    ∃ j y, j≤2 ∧ X≤y ∧ (j=2 → X+2≤y) ∧ Path c I x (I+j) y := by
  by_cases done : X≤x
  · exact ⟨0,x,by decide,done,by omega,.refl _ _⟩
  have hh := s.big
  have benefit (v : Nat) (le : X≤v+6*h+1) (lt : v<X) : 4*h≤R.s v+c+15 := by
    have d := R.subadd v (X-1-v)
    rw [Nat.add_sub_of_le (by omega : v≤X-1)] at d
    have := Sort.shortDigits hh (by omega : X-1-v≤50*h)
    omega
  let z := x+R.s x+c-R.s I
  have ready : R.s I≤x := by omega
  have step : z+R.s I=x+R.s x+c := by unfold z;omega
  by_cases first : X≤z
  · exact ⟨1,z,by decide,first,by omega,.step step (.refl _ _)⟩
  have := benefit x low (by omega)
  have := benefit z (by omega) (by omega)
  have cost := R.addSmall I 1
  let y := z+R.s z+c-R.s (I+1)
  have high : X+2≤y := by unfold y;omega
  exact ⟨2,y,by decide,by omega,fun _ => high,.step step (.step (by unfold y;omega) (.refl _ _))⟩

end Classification.Six.Rows

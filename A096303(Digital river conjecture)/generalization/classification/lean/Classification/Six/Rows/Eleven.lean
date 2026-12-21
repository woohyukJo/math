import Classification.Six.Rows.Defs
import Classification.Six.Unit.Speed

namespace Classification.Six.Rows

/-- The clock and position share the same boundary. The reverse
    comparison for the sorting scale controls every shortfall. -/
private theorem hold {h i x : Nat} {f : Nat → Nat} (s : Sort.Scale h f)
    (time : i≤4*6^(h-1)) (hit : 4*6^(h-1)≤x) :
    ∃ y, 4*6^(h-1)≤y+6*h+1 ∧ Path 2 i x (4*6^(h-1)) y := by
  let I := 4*6^(h-1)
  have hh := s.big
  have size : 300*(h-1)+600<6^(h-1) := Reverse.growth R _ (by omega)
  have cost : ∀ t<I, R.s (I-1-t)+R.s t=R.s (I-1) :=
    (Half.row (by omega : 2≤h-1) (by decide : Half.test 0 3 4 4=true)).cost
  have weight : R.s (I-1)=3+5*(h-1) := by
    unfold I
    rw [Half.prior (by decide : 0<4),R.small (4-1) (by decide)]
  suffices go : ∀ n t v, t+n=I → I≤v+1+f n →
      ∃ y, I≤y+6*h+1 ∧ Path 2 t v I y from
    go (I-i) i x (by unfold I;omega) (by unfold I;omega)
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
    have clock := cost t (by omega)
    rw [show I-1-t=n by omega] at clock
    have enough : I+R.s t≤v+R.s v+2+1+f n := by
      by_cases high : I≤v
      · have := s.low n;omega
      have d := R.subadd v (I-1-v)
      rw [Nat.add_sub_of_le (by omega : v≤I-1)] at d
      have := s.next n (I-1-v) (by omega)
      omega
    have := s.high n
    let z := v+R.s v+2-R.s t
    have step : z+R.s t=v+R.s v+2 := by unfold z I at *;omega
    obtain ⟨y,high,p⟩ := ih (t+1) z (by omega) (by omega)
    exact ⟨y,high,.step step p⟩

/-- Removing 2Q from the clock turns the coefficient-four path into a
    coefficient-two comparison. Its upper bound rules out early exits. -/
theorem eleven {h : Nat} {f : Nat → Nat} (s : Sort.Scale h f) :
    ∃ y, 4*6^(h-1)≤y+6*h+1 ∧ y≤4*6^(h-1)+2*6^(h-8)+4 ∧
      Fast.Below 4 (6^h) (2*6^(h-1)+1) 11 (6^h) y := by
  have hh := s.big
  have room : 300*(h-1)+600<6^(h-1) := Reverse.growth R _ (by omega)
  have size : 6^h=6*6^(h-1) := by rw [← Nat.pow_succ',show (h-1).succ=h by omega]
  have gap : 2*6^(h-8)<6^(h-1) := R.double (by omega : h-8<h-1)
  have tag : Tagged 2 2 0 1 11 := by unfold Tagged phase side;decide
  have align : 36 ∣ 4*6^(h-1) := Half.div36 _ (by omega)
  obtain ⟨i,x,time,top,p⟩ := Six.exit (by unfold Mode;decide) tag align (by omega) (by decide)
  obtain ⟨y,low,q⟩ := hold s time top
  have run := p.trans q
  have cap (t v : Nat) (r : Path 2 1 11 t v) (lt : t≤4*6^(h-1)) :
      v≤t+2*6^(h-8)+4 :=
    Unit.speed (by decide) (by omega : 38≤h) (by omega) (by omega) tag (fromPath r)
  have below : Fast.Below 2 (6^h) 1 11 (4*6^(h-1)) y :=
    Fast.below run (fun t v r lt => by have := cap t v r lt;omega)
  refine ⟨y,low,cap _ _ run (Nat.le_refl _),?_⟩
  have pay (t : Nat) (ht : t<4*6^(h-1)) : R.s (2*6^(h-1)+t)+2=R.s t+4 := by
    rw [Half.splitPrefix _ (by decide : Half.clean 2 4=true) ht,Half.scaled,R.small 2 (by decide)]
    omega
  have result := Half.pushClock below pay
  rw [show 2*6^(h-1)+4*6^(h-1)=6^h by omega] at result
  exact result

end Classification.Six.Rows

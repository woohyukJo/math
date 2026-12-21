import Classification.Decimal.Grid.Test

namespace Classification.Decimal.Grid

/-- Compare two equal-length intervals from the right endpoint down. -/
private def compareDigits (X V : Nat) : Nat → Bool
  | 0 => true
  | n+1 => (dig (V+n)==dig (X+n)+1) && compareDigits X V n

private theorem compareDigitsSound {X V n : Nat} (g : compareDigits X V n=true) :
    ∀ t<n, dig (V+t)=dig (X+t)+1 := by
  induction n with
  | zero => intro t h;omega
  | succ n ih =>
    rw [compareDigits,Bool.and_eq_true,beq_iff_eq] at g
    intro t h
    by_cases last : t=n
    · rw [last];exact g.1
    exact ih g.2 t (by omega)

def valid (X T Y U : Nat) : Bool :=
  decide (X<Y) && decide (Y≤10000) && decide (U≤100000) &&
    (U==10*(T/10+(Y-X))) && compareDigits X (T/10) (Y-X)

theorem validSound {X T Y U : Nat} (g : valid X T Y U=true) :
    X<Y ∧ Y≤10000 ∧ U=10*(T/10+(Y-X)) ∧
      ∀ t<Y-X, D.s (T/10+t)=D.s (X+t)+1 := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at g
  obtain ⟨⟨⟨⟨lt,lim⟩,top⟩,eq⟩,digits⟩ := g
  refine ⟨lt,lim,eq,?_⟩
  intro t ht
  rw [digEq (T/10+t) (by omega),digEq (X+t) (by omega)]
  exact compareDigitsSound digits t ht

set_option maxRecDepth 4096 in
theorem slide800 : valid 1000 2000 1800 10000=true := by
  decide +kernel

end Classification.Decimal.Grid

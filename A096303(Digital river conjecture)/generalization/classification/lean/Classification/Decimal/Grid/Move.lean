import Classification.Decimal.Grid.Clock
import Classification.Decimal.Grid.Wait
import Classification.Decimal.Grid.Test

namespace Classification.Decimal.Grid
open Envelope

variable {c X T Y U Z k i x j y : Nat}

/-- Every prefix of the given comparison up to clock T stays below X
    with an explicit allowance for the next change of coordinates. -/
def At (c k i x X T : Nat) :=
  x≤space k X+10^(k-13) ∧ ∀ ⦃j y⦄, Track c 0 i x j y →
    j≤time k T → y≤space k X+10^(k-13)

theorem move (hk : 80≤k) (hc : 2≤c ∧ c≤5) (tag : Tagged c 0 i x)
    (start : At c k i x X T) (g : Arrow c X T Y U Z) : At c k i x Y U := by
  have lim := Nat.le_of_lt g.range
  have size : 10^(k-13)≤slack k := D.pow_mono (by omega : k-13≤k-9)
  have sx := start.1
  have gap : space k X+slack k<space k Y := by
    have t := Nat.mul_le_mul_right (10^(k+4)) g.grow
    rw [Nat.succ_mul X] at t
    have : 10^(k-9)<10^(k+4) := D.powStrict (by omega : k-9<k+4)
    unfold space slack;omega
  have first : ∀ ⦃j y⦄, Track c 0 i x j y → j≤time k Z+slack k → y<space k Y := by
    intro j y p hi
    by_cases early : j≤time k T
    · have := start.2 p early;omega
    by_cases late : time k T≤i
    · exact exclude (by omega : 64≤k) hc.2 g.grow lim g.begins g.cut g.price late hi (by omega) tag p
    obtain ⟨v,b,a⟩ := p.cutAt (by omega : i≤time k T) (by omega)
    exact exclude (by omega : 64≤k) hc.2 g.grow lim g.begins g.cut g.price (Nat.le_refl _) hi
      (Nat.le_trans (start.2 b (Nat.le_refl _)) (Nat.add_le_add_left size _)) (b.tagged tag) a
  refine ⟨by omega,?_⟩
  intro j y p hi
  by_cases early : j≤time k Z+slack k
  · exact Nat.le_trans (Nat.le_of_lt (first p early)) (Nat.le_add_right _ _)
  have lt : Z<U := by
    by_cases b : U≤Z
    · have : time k U≤time k Z := Nat.mul_le_mul_right _ b;omega
    omega
  have cost := g.waits.resolve_left (by omega)
  by_cases later : time k Z+slack k≤i
  · exact wait hk hc lim lt cost later hi (by omega) tag p
  obtain ⟨v,b,a⟩ := p.cutAt (by omega : i≤time k Z+slack k) (by omega)
  exact wait hk hc lim lt cost (Nat.le_refl _) hi
    (Nat.le_of_lt (first b (Nat.le_refl _))) (b.tagged tag) a

abbrev Rows := List (Nat × Nat × Nat)

def verify (c : Nat) : Nat → Nat → Nat → Nat → Rows → Bool
  | X,T,F,G,[] => X==F && T==G
  | X,T,F,G,(Y,U,Z)::rows => massTest c X T Y U Z && verify c Y U F G rows

theorem follow {F G : Nat} {rows : Rows} (hk : 80≤k) (hc : 2≤c ∧ c≤5)
    (tag : Tagged c 0 i x) (start : At c k i x X T)
    (test : verify c X T F G rows=true) : At c k i x F G := by
  induction rows generalizing X T with
  | nil =>
    simp only [verify,Bool.and_eq_true,beq_iff_eq] at test
    rw [← test.1,← test.2];exact start
  | cons row rest ih =>
    obtain ⟨Y,U,Z⟩ := row
    rw [verify,Bool.and_eq_true] at test
    exact ih (move hk hc tag start (checked test.1)) test.2

theorem initial (small : x≤space k X+10^(k-13)) : At c k i x X 0 := by
  refine ⟨small,?_⟩
  intro j y p hi
  rw [time,Nat.zero_mul] at hi
  have := p.time
  rw [p.same (by omega)]
  exact small

end Classification.Decimal.Grid

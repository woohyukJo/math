import Classification.Decimal.Front.Dip

namespace Classification.Decimal.Lag
open Envelope

/-- Only the inputs must stay two units behind the clock. -/
inductive Trail : Nat → Nat → Nat → Nat → Prop
  | start {i x} (tag : Tagged 2 0 i x) : Trail i x i x
  | step {i x j y z} (past : Trail i x j y) (lag : y+2≤j)
      (le : z+D.s j≤y+D.s y+2)
      (update : phase 2 0 (j+1) z=2*phase 2 0 j y%9) : Trail i x (j+1) z

variable {i x j y : Nat}

theorem Trail.track (p : Trail i x j y) : Track 2 0 i x j y := by
  induction p with
  | start => exact .start
  | step _ _ le e ih => exact .step ih le e

theorem Trail.tag (p : Trail i x j y) : Tagged 2 0 i x := by
  induction p with
  | start t => exact t
  | step _ _ _ _ ih => exact ih

theorem Trail.last (p : Trail i x j y) : Tagged 2 0 j y := p.track.tagged p.tag

theorem Trail.cut {b : Nat} (p : Trail i x j y) (lo : i≤b) (hi : b<j) :
    ∃ z, Trail i x b z ∧ Trail b z j y ∧ z+2≤b := by
  induction p with
  | start => omega
  | @step t v w past lag le e ih =>
    by_cases eq : b=t
    · subst b;exact ⟨v,past,.step (.start past.last) lag le e,lag⟩
    obtain ⟨z,l,r,a⟩ := ih (by omega)
    exact ⟨z,l,.step r lag le e,a⟩

end Classification.Decimal.Lag

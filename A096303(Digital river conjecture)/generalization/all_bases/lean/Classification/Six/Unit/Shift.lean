import Classification.Six.Track

namespace Classification.Six.Unit

private theorem shiftedPhase (i x : Nat) : phase 2 0 (i+1) x=phase 1 0 i x := by
  unfold phase;omega

theorem shift {i x j y : Nat} (tag : Tagged 1 1 0 i x) (path : Track 1 0 i x j y) :
    Tagged 2 2 0 (i+1) x ∧ Track 2 0 (i+1) x (j+1) y := by
  constructor
  · have same : side 2 (i+1)=side 1 i := by unfold side;split <;> split <;> omega
    refine ⟨.inr rfl,?_⟩
    rw [shiftedPhase,same]
    exact tag.2
  induction path with
  | start => exact .start
  | @step t v w _ le e ih =>
    have cost := R.addSmall t 1
    apply Track.step ih (by omega)
    rw [shiftedPhase,shiftedPhase]
    exact e

private theorem removeCost {c d i x : Nat} (le : d%5≤x) :
    phase c d i x=phase c 0 i (x-d%5) := by
  unfold phase;omega

/-- At coefficient two, the only possible crossing from below the
    translation is at clock zero from d−1. Its phase is zero, so the
    tag excludes it and the entire track can be translated. -/
theorem relaxExact {i x j y a c d : Nat} (hc : c≤2) (tag : Tagged a c d i x)
    (path : Track c d i x j y) (last : d%5≤y) :
    d%5≤x ∧ Tagged a c 0 i (x-d%5) ∧ Track c 0 i (x-d%5) j (y-d%5) := by
  induction path with
  | start =>
    unfold Tagged at tag
    rw [removeCost last] at tag
    exact ⟨last,tag,.start⟩
  | @step t v w prev le e ih =>
    have input : d%5≤v := by
      have below : d%5≤d := Nat.mod_le _ _
      have digit := R.s_self v
      by_cases early : t=0
      · have code := prev.tagged tag
        unfold Tagged phase side at code
        rw [if_pos (by omega : t%2=0)] at code
        omega
      have := R.s_pos t (by omega)
      omega
    have digits := R.addSmall (v-d%5) (d%5)
    rw [Nat.sub_add_cancel input] at digits
    obtain ⟨bound,initial,q⟩ := ih input
    rw [removeCost last,removeCost input] at e
    exact ⟨bound,initial,.step q (by omega) e⟩

theorem relax {i x j y a c d : Nat} (hc : c≤2) (tag : Tagged a c d i x)
    (path : Track c d i x j y) (last : d%5≤y) :
    ∃ t v, i≤t ∧ v≤x ∧ Tagged a c 0 t v ∧ Track c 0 t v j (y-d%5) := by
  obtain ⟨_,initial,q⟩ := relaxExact hc tag path last
  exact ⟨i,x-d%5,Nat.le_refl _,Nat.sub_le _ _,initial,q⟩

end Classification.Six.Unit

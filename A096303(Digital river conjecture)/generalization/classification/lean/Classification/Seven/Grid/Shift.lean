import Classification.Seven.Grid.Route

namespace Classification.Seven.Grid

theorem shift {i x j y : Nat} (tag : Tagged 2 0 i x) (path : Track 2 0 i x j y) :
    Tagged 3 0 (i+1) x ∧ Track 3 0 (i+1) x (j+1) y := by
  have eq (t v : Nat) : phase 3 0 (t+1) v=phase 2 0 t v := by unfold phase;omega
  constructor
  · unfold Tagged;rw [eq];exact tag
  induction path with
  | start => exact .start
  | @step t v w _ le e ih =>
    have := R.addSmall t 1
    exact .step ih (by omega) (by rw [eq,eq];exact e)

theorem two {h i x j y : Nat} (hh : 89≤h)
    (small : x≤4*7^(h-3)+7^(h-19))
    (bound : j≤2*7^(h-1)+7^(h-5))
    (tag : Tagged 2 0 i x) (p : Track 2 0 i x j y) : y<7^h := by
  obtain ⟨a,b⟩ := shift tag p
  exact window hh small (by omega) a b

end Classification.Seven.Grid

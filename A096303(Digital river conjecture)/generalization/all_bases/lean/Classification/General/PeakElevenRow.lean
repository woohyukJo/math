import Classification.General.PeakEleven
import Classification.General.PeakRotations
import Classification.General.GroupTiming

/-! Apply the four directly checked words to the actual base-eleven
row and to the coefficient field of its timing data. -/
namespace Classification.General.PeakWord

open Matched

theorem eleven_word (k : Nat) (hk : k < 4) : check 11 0 ↑(2^k*2 : Nat) = true := by
  obtain ⟨a, b, c, d⟩ := eleven_results
  rw [check, decide_eq_true_eq, show floor 11 0 = 60 by decide]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with h | h | h | h
  · subst k
    exact Nat.le_trans (Nat.le_of_eq a) (by decide)
  · subst k
    exact Nat.le_of_eq b
  · subst k
    exact Nat.le_trans (Nat.le_of_eq c) (by decide)
  · subst k
    exact Nat.le_trans (Nat.le_of_eq d) (by decide)

theorem eleven_rotations (g : Nat) : rotationCheck 11 2 4 g 0 = true := by
  unfold rotationCheck
  apply List.all_eq_true.mpr
  intro k hk
  split
  · exact eleven_word k (List.mem_range.mp hk)
  rfl

private theorem row_metadata_eleven :
    Obstruction.rows.all (fun r => decide (r.b = 11 → r.x = 2 ∧ r.ell = 4 ∧ r.groups = 1)) = true :=
  by decide +kernel

private theorem data_eleven :
    Requests.estimates.all (fun D => decide (D.b = 11 → D.floor = [1])) = true :=
  by decide +kernel

variable {r : Obstruction.Row} {D : Requests.Data}

theorem eleven_peak (hr : r ∈ Obstruction.rows) (hb : r.b = 11) (g : Nat) :
    ∀ {a : Int}, a ≤ 0 → PeakAt r.b a (2*r.b^21) (Group r g) := by
  obtain ⟨hx, hℓ, _⟩ := of_decide_eq_true (List.all_eq_true.mp row_metadata_eleven _ hr) hb
  have cert : rotationCheck r.b r.x r.ell g 0 = true := by
    rw [hb, hx, hℓ]
    exact eleven_rotations g
  intro a ha p lo hi x le seg ok phase
  exact (rotationCheck_sound hr (by decide) cert).linear hr (by decide) ha le seg ok phase

/-- The peak field of GroupTiming.Bounds for the checked base-eleven data. -/
theorem eleven_peak_field (hr : r ∈ Obstruction.rows) (hb : r.b = 11)
    (hd : D ∈ Requests.estimates) (key : D.b = r.b) :
    ∀ g < r.groups, ∃ K, PeakAt r.b (GroupTiming.localFloor D g-1) K (Group r g) := by
  obtain ⟨_, _, hg⟩ := of_decide_eq_true (List.all_eq_true.mp row_metadata_eleven _ hr) hb
  have floor := of_decide_eq_true (List.all_eq_true.mp data_eleven _ hd) (key.trans hb)
  intro g h
  have eq : GroupTiming.localFloor D g-1 = 0 := by
    rw [GroupTiming.localFloor, floor, show g = 0 by omega]
    decide
  rw [eq]
  exact ⟨_, eleven_peak hr hb g (Int.le_refl _)⟩

end Classification.General.PeakWord

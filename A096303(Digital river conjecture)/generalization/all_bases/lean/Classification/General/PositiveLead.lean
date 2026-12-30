import Classification.General.InverseHit
import Classification.General.ProjectionTrace

/-! The positive-lead condition for the stable labels of every checked
row. At coefficients through ceil(b/3), only the two last-cell estimates
are needed to apply the terminal projection theorem. -/
namespace Classification.General

namespace Obstruction

variable {r : Row}

theorem row_radix (hr : r ∈ rows) : 11 ≤ r.b ∧ r.b ≤ 256 ∧ 0 < r.x ∧ r.x < r.b-1 := by
  have h := row_metadata hr
  simp only [Row.metadata, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨bounds, _⟩, _⟩, _⟩, _⟩, _⟩ := h
  exact ⟨bounds.1, bounds.2.1, bounds.2.2.1, bounds.2.2.2.1⟩

theorem row_stable_nonzero (hr : r ∈ rows) : Projection.StableNonzero r.b ↑r.x := by
  obtain ⟨_, _, positive, small⟩ := row_radix hr
  have period := row_period hr
  refine ⟨?_, r.ell, period.pos, ?_⟩
  · rw [← Int.ofNat_emod, Nat.mod_eq_of_lt small]
    omega
  · have eq := congrArg (fun x : Nat => (x : Int)) period.hit
    dsimp only at eq
    rwa [Int.ofNat_emod, Int.ofNat_emod, Int.ofNat_mul, Int.natCast_pow, Int.ofNat_two] at eq

end Obstruction

namespace Projection

variable {r : Obstruction.Row} {A : Int} {h N : Nat}

theorem RowLabel.stable_nonzero {allow : Nat → Prop} {p : Int}
    (hp : RowLabel r allow p) (hr : r ∈ Obstruction.rows) : StableNonzero r.b p := by
  obtain ⟨k, _, rfl⟩ := hp
  rw [Int.ofNat_mul, Int.natCast_pow, Int.ofNat_two]
  exact (Obstruction.row_stable_nonzero hr).advance k

/-- The conclusion holds on any chosen collection of groups in a row. -/
theorem groups_positive_at (hr : r ∈ Obstruction.rows) (ha : A ≤ ↑((r.b+2)/3 : Nat))
    (hh : 2 ≤ h) (allow : Nat → Prop) :
    PositiveAt r.b A square (Phases r.b A (RowLabel r allow)) h := by
  have := (Obstruction.row_radix hr).1
  exact positive_at (by omega) ha hh (fun _ label => label.stable_nonzero hr)

theorem row_positive_at (hr : r ∈ Obstruction.rows) (ha : A ≤ ↑((r.b+2)/3 : Nat))
    (hh : 2 ≤ h) : PositiveAt r.b A square (RowClass r A) h :=
  groups_positive_at hr ha hh (fun _ => True)

theorem row_window_of_cells (hr : r ∈ Obstruction.rows) (ha : A ≤ ↑((r.b+2)/3 : Nat))
    (est : ∀ h ≥ N, CellEstimate r.b A square (RowClass r A) h) :
    ∃ n T W : Nat, Window r.b A square (RowClass r A) n T W := by
  have := (Obstruction.row_radix hr).1
  exact row_window (N := N+2) hr (by omega) (fun h hh => est h (by omega))
    (fun h hh => row_positive_at hr ha (by omega))

end Projection

open Projection

/-- The physical application now has no additional lead hypothesis. -/
theorem FiniteEntrance.eventual_capture_of_cells {r : Obstruction.Row} {A : Int} {N : Nat}
    (hr : r ∈ Obstruction.rows) (ha : A ≤ ↑((r.b+2)/3 : Nat))
    (est : ∀ h ≥ N, CellEstimate r.b A square (RowClass r A) h) :
    ∃ n T W : Nat, ∀ h ≥ n, ∀ {e d0 Y x k : Nat},
      BridgeBoundary r.b e d0 h Y A →
      (2^k*r.x+(x+e)) % (r.b-1) = 0 → FiniteEntrance.FreshMark r.b e h Y x A →
      EarlyHit r.b e (r.b^h) Y T W x := by
  have := (Obstruction.row_radix hr).1
  exact FiniteEntrance.eventual_capture (N := N+2) hr (by omega)
    (fun h hh => est h (by omega)) (fun h hh => row_positive_at hr ha (by omega))

end Classification.General

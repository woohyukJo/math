import Classification.General.PreLawMeet
import Classification.General.PreLocal

/-!
Only the density of the successful images remains on the unit side.
A suitable clock can be chosen separately for each tag and boost.
-/
namespace Classification.General.PreNearby
open Physical.Pre GroupTiming Matched LinePortion

def Images (r : Obstruction.Row) (D : Requests.Data) :=
  ∀ i < r.groups, Realizes r.b (unitAt r D i) 0 (Group r i) →
    ∀ m : Nat, unitAt r D i+m < D.C → ∀ p, Group r i p →
      ∃ s C, Net r.b (unitAt r D i) p m s C

theorem sparse {r : Obstruction.Row} {D : Requests.Data}
    (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b)
    (net : Images r D) : SparseStarts r D := by
  intro i hi line m cheap p ok
  obtain ⟨s,C,h⟩ := net i hi line m cheap p ok
  have cov := Requests.record_covered mem
  have := min_le_floor cov hi
  have := (unit_spec cov hi).1
  have := (room mem hb).2
  exact from_net (by omega) (by omega) h

end Classification.General.PreNearby

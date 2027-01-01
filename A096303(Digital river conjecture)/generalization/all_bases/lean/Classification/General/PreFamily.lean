import Classification.General.PreFamilyCommon

/-! The four-word comparison supplies the affine family. The first table provides the fixed mesh and the next table provides the reverse bounds. -/
namespace Classification.General.PreFast
open Matched PreTag
variable {b g k h n l m i j J V K L d w t lo u v R M H s r : Nat}
  {allow : Int → Prop} {p π : Int} {x y : Nat → Nat}

open Physical.Pre OrderedCharge.Batch

/-- A comparison of four words, stated only for the case of two
synchronized tables at consecutive prices. -/
def Four (r : Obstruction.Row) (D : Requests.Data) : Prop :=
  ∀ i < r.groups, ¬Pass r D i → First r i (fastAt r D i) →
  fastAt r D i ≤ PreTail.low r+2 → ∀ L U N P, FastRecords r D i (fastAt r D i) L U N P →
  ∀ T W M Q, PreNext.Table r i (fastAt r D i+1) T W M Q →
  (∃ H, ∀ k ≥ H, Merges r.b (fastAt r D i+1) (Group r i) k) →
  Sync.Choices r.b (fastAt r D i) (Group r i)


theorem programs {r : Obstruction.Row} {D : Requests.Data}
    (verified : Verified largeJobs)
    (checked : PeakBatch.parts.all PeakBatch.Part.test=true)
    (mem : (r,D) ∈ Requests.records) (hb : 128≤r.b)
    (speed : Speeds r D) (choose : Four r D) : Programs r D := by
  intro i hi fail first top L U N P records T W M Q table merge
  have hr := row_mem mem
  have ok := choose i hi fail first top L U N P records T W M Q table merge
  have pos : 0<Sync.divisor r.b := by
    unfold Sync.divisor
    exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
  exact Sync.to_families hb (fun k h => rotates_group hr h i)
    (Sync.supplied verified checked mem hb speed hi fail records table pos) ok

end Classification.General.PreFast

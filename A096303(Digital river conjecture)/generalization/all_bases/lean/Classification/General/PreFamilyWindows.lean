import Classification.General.PreWrapAgreement
import Classification.General.PreWrapPrice

/-! The remaining height selection concerns late final resets and the shorter signed system. The affine family no longer occurs in that selection. -/
namespace Classification.General.PreFast
open Matched PreTag
variable {b g k h n l m i j J V K L d w t lo u v R M H s r : Nat}
  {allow : Int → Prop} {p π : Int} {x y : Nat → Nat}

open Physical.Pre OrderedCharge.Batch

def Windows (r : Obstruction.Row) (D : Requests.Data) : Prop :=
  ∀ i < r.groups, ¬Pass r D i → First r i (fastAt r D i) →
  fastAt r D i ≤ PreTail.low r+2 → ∀ L U N P, FastRecords r D i (fastAt r D i) L U N P →
  ∀ T W M Q, PreNext.Table r i (fastAt r D i+1) T W M Q →
  (∃ H, ∀ k ≥ H, Merges r.b (fastAt r D i+1) (Group r i) k) →
  PreMesh.Words r.b (fastAt r D i) (Group r i) →
  ∀ B, Sync.Select r.b (fastAt r D i) B (Group r i)

theorem four {r : Obstruction.Row} {D : Requests.Data}
    (verified : Verified largeJobs)
    (checked : PeakBatch.parts.all PeakBatch.Part.test=true)
    (mem : (r,D) ∈ Requests.records) (hb : 128≤r.b)
    (peaks : PeakBatch.Peaks r D) (speed : Speeds r D) (get : Windows r D) :
    Four r D := by
  intro i hi fail first upper L U N P records T W M Q table merge
  have hr := row_mem mem
  obtain ⟨K,est⟩ := estimates mem hb peaks speed hi
  have := PreTail.low_bound (by omega : 3≤r.b)
  have := est.low
  have price : PreTrack.Price r.b (fastAt r D i) (fastAt r D i+1) :=
    ⟨hb,(Obstruction.row_radix hr).2.1,by omega,by omega,by omega,by omega⟩
  have words := PreMesh.from_failure verified checked mem hb speed hi fail records
  have prep := Sync.ready hr price words table est.peak (Sync.price_bound mem hb upper)
  exact Sync.choice hb (by omega) prep
    (get i hi fail first upper L U N P records T W M Q table merge words (Sync.cost r.b K))

end Classification.General.PreFast

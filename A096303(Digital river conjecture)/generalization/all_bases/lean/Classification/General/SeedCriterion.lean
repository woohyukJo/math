import Classification.General.UnitCover

/-! The remaining wide hypotheses now refer to one finite order only. -/
namespace Classification.General.Physical.Post

open UnitTurn

variable {b m α e x y : Nat} {r : Obstruction.Row} {D : Requests.Data}

def WideSeeds (r : Obstruction.Row) (D : Requests.Data) : Prop :=
  ∀ i < r.groups, needed r i = true → postWidth D (next r i) = 3 →
    Seed r (D.C-1) (next r i)

theorem WideSeeds.losses (S : WideSeeds r D) (mem : (r,D) ∈ rows)
    (peaks : PeakBatch.parts.all PeakBatch.Part.test = true)
    (large : OrderedCharge.Batch.Verified OrderedCharge.Batch.largeJobs)
    (words : UnitEval.jobs.all UnitEval.checked = true) : WideLosses r D :=
  fun _ hi use width => propagate7 peaks mem hi use width
    (UnitPrice.requested large mem hi use width) (UnitEval.short words mem hi use width)
    (S _ hi use width)

theorem meet_of_seeds (hb : 11 ≤ b) (upper : b ≤ 127)
    (factor : b-1=2^α*m) (odd : m%2=1) (S : ForBase b Starts)
    (seed : ForBase b WideSeeds)
    (peaks : PeakBatch.parts.all PeakBatch.Part.test = true)
    (large : OrderedCharge.Batch.Verified OrderedCharge.Batch.largeJobs)
    (words : UnitEval.jobs.all UnitEval.checked = true)
    (speed : ForBase b OrderedCharge.Batch.Speeds) (hx : Permitted e x) (hy : Permitted e y) :
    Meet b e x y ↔ ∃ n, (x+e)%m = 2^n*(y+e)%m := by
  apply meet_of_losses hb upper factor odd S _
    (fun _ _ mem _ => PeakBatch.all_peaks_of_checked peaks (List.mem_filter.mp mem).1)
    speed hx hy
  intro r D mem eq
  exact (seed r D mem eq).losses mem peaks large words

end Classification.General.Physical.Post

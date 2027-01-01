import Classification.General.PrePrices

/-! The fixed-clock and peak data no longer appear among the
hypotheses on the broad rows. The remaining input concerns prices
and admissible placements on the group before the last hold.
-/
namespace Classification.General.Physical.Pre

open OrderedCharge.Batch

def Remaining (r : Obstruction.Row) (D : Requests.Data) (e m : Nat) : Prop :=
  ∃ unit tag, UnitPrices r D unit ∧ Failures r tag ∧
    PlacementTests (choice r D unit tag) e m

def Inputs (b e m : Nat) :=
  ∀ r D, (r,D) ∈ Requests.records → r.b = b → Remaining r D e m

variable {b e m α : Nat}

/-- Any supplied unit price and failure labels are independent of
the previously verified early-exit estimates. -/
theorem reduce (hb : 128 ≤ b) (source : Inputs b e m)
    (tests : WideWitness.jobs.all WideWitness.test = true)
    (peaks : ∀ r D, (r,D) ∈ Requests.records → PeakBatch.Peaks r D)
    (speed : ∀ r D, (r,D) ∈ Requests.records → Speeds r D) :
    ReducedInputs b m e := by
  intro r hr base
  obtain ⟨D,hd,cov⟩ := Requests.row_covered hr
  have digit := cov.shape.1
  have key := cov.shape.2.1
  have mem := identified hr hd digit key
  obtain ⟨unit,tag,U,F,place⟩ := source r D mem base
  have large : 128 ≤ r.b := by omega
  refine ⟨D,hd,digit,key,choice r D unit tag,?_,?_,place⟩
  · exact prepared mem large (peaks _ _ mem) (speed _ _ mem) U F
  exact launches tests mem large unit _ _

theorem classify (hb : 128 ≤ b) (top : b ≤ 256) (factor : b-1=2^α*m)
    (odd : m%2=1) (source : Inputs b e m)
    (tests : WideWitness.jobs.all WideWitness.test = true)
    (peaks : ∀ r D, (r,D) ∈ Requests.records → PeakBatch.Peaks r D)
    (speed : ∀ r D, (r,D) ∈ Requests.records → Speeds r D) :
    ExactCycles b m e :=
  (reduce hb source tests peaks speed).inputs.classify (by omega) top factor odd

end Classification.General.Physical.Pre

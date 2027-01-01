import Classification.General.PreInnerGroup

/-!
The two rational comparisons in the range of the checked row table.
All 129 base tests are closed by ordinary kernel arithmetic. The only
external inputs are the existing peak and speed theorems on rows at b.
-/
namespace Classification.General.PreInner

open Mass
open OrderedCharge.Batch (Speeds)

def light (b : Nat) : Weight := ⟨13*b-1,13*b⟩
def heavy (b : Nat) : Weight := ⟨2*b-11,2*b⟩
def index (b : Nat) := b/13
def cutoff (b : Nat) := b-index b-8*b/119

def Prices (b : Nat) :=
  Calibrated b (light b) ∧ Calibrated b (heavy b) ∧
    Tests b (index b) (cutoff b) (price b) (light b) (heavy b)

instance (b : Nat) : Decidable (Prices b) := by
  unfold Prices Calibrated Tests
  infer_instance

set_option exponentiation.threshold 65536 in
set_option maxRecDepth 8000 in
theorem checked : (List.range 129).all (fun n => decide (Prices (128+n))) = true := by
  decide +kernel

theorem prices {b : Nat} (hb : 128 ≤ b) (top : b ≤ 256) : Prices b := by
  obtain ⟨i,rfl⟩ := Nat.le.dest hb
  exact of_decide_eq_true (List.all_eq_true.mp checked i (List.mem_range.mpr (by omega)))

/-- The local inner exit for the entire row-table range above 127. -/
theorem finite {b m α K : Nat} (hb : 128 ≤ b) (top : b ≤ 256)
    (fac : b-1 = 2^α*m) (hm : m%2=1) (hK : denominator b ≤ K)
    (peaks : ∀ r D, (r,D) ∈ Requests.records → r.b = b → PeakBatch.Peaks r D)
    (speeds : ∀ r D, (r,D) ∈ Requests.records → r.b = b → Speeds r D) :
    ∃ T W, LocalExitLaw b m T W K (price b) := by
  obtain ⟨left,right,test⟩ := prices hb top
  exact (rates_of_records hb top peaks speeds).local_exit (choose hb).1 left right test fac hm hK

end Classification.General.PreInner

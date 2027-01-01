import Classification.General.PreGraphRun

/-! Two strict tests for the first cell of a wide launch. Both endpoint roundings are in the unfavorable direction and all 129 radices are checked by kernel reduction. -/
namespace Classification.General.PreFast.FastGraph
open Matched Chain
open PreTerminal (Mark Seen Event)
variable {b h g k r F l i j q d n t K L U N W M lo hi u v s H T Y : Nat}
  {allow : Int → Prop} {p A π : Int} {x y : Nat → Nat} {c a e : Mark}

open Sync.Grid

instance testDecidable (b q d u v w : Nat) (z : Mass.Weight) :
    Decidable (Test b q d u v w z) := by unfold Test;infer_instance
instance validDecidable (b q u v x y : Nat) (s : Bool) :
    Decidable (Valid b q u v x y s) := by unfold Valid;infer_instance

def allowance (b : Nat) := (7*b+7)/8

def FirstCell (b : Nat) : Prop :=
  Valid b 0 0 (b/10) (allowance b) b false ∧ Valid b 1 (b/10) b 1 (width b) true

instance firstDecidable (b : Nat) : Decidable (FirstCell b) := by
  unfold FirstCell;infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem checked : (List.range 129).all (fun n => decide (FirstCell (128+n))) = true := by
  decide +kernel

theorem tests (hb : 128≤b) (cap : b≤256) : FirstCell b := by
  obtain ⟨j,rfl⟩ := Nat.le.dest hb
  exact of_decide_eq_true (List.all_eq_true.mp checked j (List.mem_range.mpr (by omega)))

end Classification.General.PreFast.FastGraph

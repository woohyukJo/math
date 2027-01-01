import Classification.General.WideFinish
import Classification.General.WideWitnessCover
import Classification.General.HoldTest

/-! Supply the common early exit and all width fields of Launches
on the second finite range. The unit prices, fast prices and labels
do not enter this argument. -/
namespace Classification.General.Physical.Pre

open Matched OrderedCharge FiniteEntrance

variable {r : Obstruction.Row} {D : Requests.Data} {b : Nat}

def left (r : Obstruction.Row) (D : Requests.Data) (j : Nat) :=
  if j=1 then 1 else maxLeft r D j

def data (r : Obstruction.Row) (D : Requests.Data) (unit : Nat → Int)
    (speed : Nat → Nat) (bad : Nat → Nat → Prop) : Data r D where
  unit := unit
  speed := speed
  bad := bad
  left j _ := left r D j

theorem lower_checked : WideWitness.broad.all
    (fun u => decide (-(↑(u.1.b/4 : Nat) : Int) ≤ u.2.C)) = true := by decide +kernel

theorem prices (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b) :
    -(↑(r.b/4 : Nat) : Int) ≤ D.C ∧ D.C ≤ (r.b:Int) := by
  obtain ⟨J,_,fit⟩ := WideWitness.find mem hb
  have key : (r,D) ∈ WideWitness.broad := List.mem_filter.mpr ⟨mem,decide_eq_true hb⟩
  have bound := of_decide_eq_true (List.all_eq_true.mp lower_checked _ key)
  obtain ⟨base,_,_,price,high,_⟩ := of_decide_eq_true fit
  dsimp only at price base
  exact ⟨bound,by omega⟩

theorem common (tests : WideWitness.jobs.all WideWitness.test = true)
    (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b) :
    Launch.Early r.b D.C (AllPhases r) :=
  WideTrack.early hb (prices mem hb).1 (prices mem hb).2
    (WideWitness.good tests (List.of_mem_zip mem).1 mem hb)

theorem launches (tests : WideWitness.jobs.all WideWitness.test = true)
    (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b)
    (unit : Nat → Int) (speed : Nat → Nat) (bad : Nat → Nat → Prop) :
    Launches (data r D unit speed bad) := by
  have hr : r ∈ Obstruction.rows := (List.of_mem_zip mem).1
  have covered := Requests.record_covered mem
  refine ⟨common tests mem hb,?_,?_,?_⟩
  · intro j lo hi i _
    change beta (j+1) ≤ left r D j
    by_cases one : j=1
    · subst j; exact Nat.le_refl 1
    rw [left,if_neg one,beta,if_neg (by omega : j+1 ≠ 2)]
    exact (maxLeft_spec hr covered hi).1
  · intro j _ hi i _
    change left r D j ≤ maxLeft r D j
    have := (maxLeft_spec hr covered hi).1
    unfold left
    split <;> omega
  exact fun _ _ => .inl (Nat.le_refl 1)

end Classification.General.Physical.Pre

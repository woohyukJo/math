import Classification.General.BlockCheck
import Classification.General.BlockJobs
import Classification.General.OrderedRoster

/-!
Verify that the 60 jobs cover the 122 remaining group requests in
the 45 remaining rows. A job restricted to a single phase can only
be applied to that group. Unrestricted jobs are shared across groups.
-/

namespace Classification.General.Block.Jobs

open OrderedCharge.Batch Eval

def atGroup (r : Obstruction.Row) (g speed : Nat) (J : Job) :=
  decide (J.b = r.b ∧ J.x = r.x ∧ J.ell = r.ell ∧
    (J.slot = none ∨ J.slot = some g ∧ r.groups = J.ell ∧ J.ell ∣ J.b)) &&
      enough J (speed-1)

def covers (u : Record) :=
  allBelow (fun g => allJobs.any (atGroup u.1 g (u.2.speed[g]?.getD 0))) u.1.groups

theorem count : allJobs.length = 60 := by decide +kernel

theorem scalar_checks : allJobs.all fixed = true := by decide +kernel

theorem groups_checked : OrderedCharge.Batch.remaining.all covers = true := by decide +kernel

def arraysOK := allJobs.all (fun J => arrays J (build J))

variable {r : Obstruction.Row} {D : Requests.Data} {g : Nat}

theorem find_job (mem : (r,D) ∈ OrderedCharge.Batch.remaining) (hi : g < r.groups) :
    ∃ J ∈ allJobs, Fits J r g ∧ enough J (D.speed[g]?.getD 0 - 1) = true := by
  have ok : covers (r,D) = true := List.all_eq_true.mp groups_checked _ mem
  unfold covers at ok
  have found := checked_at ok hi
  obtain ⟨J,member,both⟩ := List.any_eq_true.mp found
  have and := Bool.and_eq_true_iff.mp both
  have fit := of_decide_eq_true and.1
  exact ⟨J,member,fit,and.2⟩

/-- A witness can be selected after the group index has been fixed.
The statement accounts for all groups in each of the 45 rows. -/
theorem of_checked (tables : arraysOK = true) (graphs : allJobs.all Search.accepts = true)
    (mem : (r,D) ∈ OrderedCharge.Batch.remaining) : Speeds r D := by
  intro i hi c line
  obtain ⟨J,key,fit,price⟩ := find_job mem hi
  have row := row_mem (List.mem_filter.mp mem).1
  have basic : fixed J = true := List.all_eq_true.mp scalar_checks _ key
  have valid : arrays J (build J) = true := List.all_eq_true.mp tables _ key
  have good : Search.accepts J = true := List.all_eq_true.mp graphs _ key
  have lower := checked_speed row fit basic valid price good line
  omega

theorem combine_all (tables : arraysOK = true) (graphs : allJobs.all Search.accepts = true)
    (ordered : Verified largeJobs) (mem : (r,D) ∈ Requests.records) :
    Speeds r D :=
  combine directJobs_verified ordered (fun _ _ => of_checked tables graphs) mem

end Classification.General.Block.Jobs

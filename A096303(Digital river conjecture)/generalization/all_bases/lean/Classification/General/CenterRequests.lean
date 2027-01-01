import Classification.General.CenterEarly
import Classification.General.CenterInputs
import Classification.General.ExitRequests

/-! Match the twenty centered phase requests with the inverse-image
jobs. The cycles and the correspondence are checked in the kernel.
The only numerical hypothesis of byClock is jobs.all test. -/
namespace Classification.General.Center

open ExitEval

def Job.valid (J : Job) :=
  decide (11 ≤ J.b ∧ -↑J.b ≤ J.a ∧ 0 < J.ell ∧ J.g < J.groups ∧
    J.offsets.length = J.ell ∧ 2^J.ell*J.x%(J.b-1) = J.x%(J.b-1))

def fits (u : Request) (J : Job) :=
  decide (J.b=u.row.b ∧ J.x=u.row.x ∧ J.ell=u.row.ell ∧ J.groups=u.row.groups ∧
    J.g=u.g ∧ J.a=u.price)

def covered (u : Request) := !u.center || jobs.any (fits u)

theorem valid_jobs : jobs.all Job.valid = true := by decide +kernel

theorem sizes : jobs.length = 20 ∧ (jobs.map (fun J => J.ell/J.groups*14)).sum = 1848 := by
  decide +kernel

set_option maxRecDepth 8000 in
theorem covered_keys : (commons++more).all covered = true := by decide +kernel

variable {u : Request} {J : Job} {I : Nat}

theorem find_job (mem : u ∈ commons ++ more) (center : u.center = true) :
    ∃ J ∈ jobs, fits u J = true := by
  have h := List.all_eq_true.mp covered_keys u mem
  simpa only [covered,center,Bool.not_true,Bool.false_or,List.any_eq_true] using h

theorem data (mem : J ∈ jobs) (fit : fits u J = true)
    (law : Recover.Law u.row u.price (u.row.b^3) u.row.b 16)
    (tested : test J = true) : Data J := by
  have ok := of_decide_eq_true (List.all_eq_true.mp valid_jobs J mem)
  obtain ⟨base,price,period,_,_,cycle⟩ := ok
  obtain ⟨bEq,xEq,_,_,_,aEq⟩ := of_decide_eq_true fit
  refine ⟨base,price,period,cycle,tested,?_⟩
  simp only [Recover.Law,Job.row,Q,bEq,xEq,aEq]
  exact @law

theorem byClock (tests : jobs.all test = true)
    (mem : u ∈ commons ++ more) (center : u.center = true)
    (law : Recover.Law u.row u.price (u.row.b^3) u.row.b 16)
    (time : V u.row.b + 1 ≤ I) : ByClock u.row.b u.price (Matched.Group u.row u.g) I := by
  obtain ⟨J,key,fit⟩ := find_job mem center
  obtain ⟨bEq,xEq,_,gEq,idx,aEq⟩ := of_decide_eq_true fit
  have run := (data key fit law (List.all_eq_true.mp tests J key)).byClock
    (by rwa [bEq] : V J.b+1 ≤ I)
  have eq : J.labels = Matched.Group u.row u.g := by
    funext p
    simp only [Job.labels,Job.label,xEq,gEq,idx,Matched.Group,Projection.RowLabel]
  rwa [eq,bEq,aEq] at run

theorem input (tests : jobs.all test = true)
    (mem : u ∈ commons ++ more) (center : u.center = true)
    (law : Recover.Law u.row u.price (u.row.b^3) u.row.b 16)
    (time : V u.row.b + 1 ≤ I) : u.Input I := by
  rw [Request.Input,if_pos center]
  exact byClock tests mem center law time

end Classification.General.Center

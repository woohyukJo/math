import Classification.General.RevBlockSound
import Classification.General.RevBlockInputs
import Classification.General.ExitRequests

/-! Exhaustion of the signed and centered recovery requests. Match
both the modulus and the entire period before using a reverse table.
At a fixed allowance it suffices to verify its smallest coefficient. -/
namespace Classification.General.RevBlock.Eval

def supports (b x ell : Nat) (A : Int) (w : Nat) (t : Task) :=
  decide (t.job.b = b ∧ t.job.x = x ∧ t.job.ell = ell) &&
    t.grids.any (fun u => decide (u.1 ≤ A ∧ u.2 = w))

def signedCheck (ts : List Task) (J : ExitEval.Job) :=
  ts.any (supports J.b J.x J.ell J.a J.e)

def centeredWidth (b : Nat) := if b < 22 then b else 1

def centerCheck (b x : Nat) (A : Int) (r : Obstruction.Row) :=
  if r.b=b ∧ r.x=x then tasks.any (supports b x r.ell A (centeredWidth b))
  else true

def centerTests :=
  ExitEval.centered.all fun u => Obstruction.rows.all (centerCheck u.1 u.2.1 u.2.2.2)

def divide : Nat → Nat → List ExitEval.Job → List Task → Bool
  | 0, _, us, ts => us.all (signedCheck ts)
  | n+1, start, us, ts =>
    let cut := start+2^n
    divide n start (us.filter (fun u => u.b < cut)) (ts.filter (fun t => t.job.b < cut)) &&
    divide n cut (us.filter (fun u => cut ≤ u.b)) (ts.filter (fun t => cut ≤ t.job.b))

theorem counts : tasks.length = 400 ∧ (tasks.map (fun t => t.grids.length)).sum = 450 :=
  by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem fixed_ok : tasks.all prelim = true := by
  simp only [tasks,parts,List.flatten_cons,List.flatten_nil,List.all_append,Bool.and_eq_true]
  all_goals repeat (apply And.intro)
  all_goals decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
theorem center_ok : centerTests = true := by
  simp only [centerTests,ExitEval.centered,List.all_cons,List.all_nil,Bool.and_eq_true]
  all_goals repeat (apply And.intro)
  all_goals decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
theorem split_ok : divide 7 0 ExitEval.roster tasks = true := by
  rw [divide, Bool.and_eq_true]
  constructor <;> rw [divide, Bool.and_eq_true]
  all_goals constructor <;> rw [divide, Bool.and_eq_true]
  all_goals constructor
  all_goals decide +kernel

end Classification.General.RevBlock.Eval

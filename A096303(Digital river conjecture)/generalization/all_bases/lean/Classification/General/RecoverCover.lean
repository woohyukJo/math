import Classification.General.RecoverSweep
import Classification.General.RecoverInputs
import Classification.General.ExitRequests
import Classification.General.ExitLayout

/-! Match each physical request to its checked order intervals.
Signed requests with identical phase cycles, coefficient, horizon,
delay and lower cutoff can use the same list even if the group
differs, since every refined test uses the entire cycle. -/
namespace Classification.General.RecoverEval

open Recover

def supports (b x ell : Nat) (a : Int) (E R first depth : Nat) (J : Job) :=
  decide (J.b=b ∧ J.x=x ∧ J.ell=ell ∧ J.a=a ∧ J.E=E ∧ J.R=R ∧
    J.first=first ∧ J.depth=depth)

def signedCheck (js : List Job) (u : ExitEval.Job) :=
  js.any (supports u.b u.x u.ell u.a u.allowance u.delay (u.h+2) (height u.b))

def centerCheck (b x : Nat) (a : Int) (r : Obstruction.Row) :=
  if r.b=b ∧ r.x=x then
    decide (-↑(b/4 : Nat) ≤ a ∧ a ≤ 2) &&
      roster.any (supports b x r.ell a (b^3) b 16 4)
  else true

def centerTests :=
  ExitEval.centered.all fun u => Obstruction.rows.all (centerCheck u.1 u.2.1 u.2.2.2)

def divide : Nat → Nat → List ExitEval.Job → List Job → Bool
  | 0, _, rows, js => rows.all (signedCheck js)
  | n+1, first, rows, js =>
    let split := first+2^n
    divide n first (rows.filter fun u => u.b < split) (js.filter fun j => j.b < split) &&
    divide n split (rows.filter fun u => split ≤ u.b) (js.filter fun j => split ≤ j.b)

def work (J : Job) :=
  (J.parts.map (fun s => ((J.b-1)*s.last+J.E)*(if s.refined then J.ell else 1))).sum

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
theorem counts : roster.length = 587 ∧
    (roster.map (fun J => J.parts.length)).sum = 12706 ∧
    (roster.map work).sum = 7962378471 := by
  constructor
  · decide +kernel
  constructor <;> decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
theorem centers : centerTests = true := by
  simp only [centerTests,ExitEval.centered,List.all_cons,List.all_nil,Bool.and_eq_true]
  all_goals repeat (apply And.intro)
  all_goals decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
theorem partition : divide 7 0 ExitEval.roster roster = true := by
  rw [divide,Bool.and_eq_true]
  constructor <;> rw [divide,Bool.and_eq_true]
  all_goals constructor <;> rw [divide,Bool.and_eq_true]
  all_goals constructor
  all_goals decide +kernel

end Classification.General.RecoverEval

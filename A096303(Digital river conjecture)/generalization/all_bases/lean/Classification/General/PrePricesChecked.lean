import Classification.General.PrePricesInputs

/-! Exact evaluation of every window weight and every pair of counts. Coverage is checked on the actual period and number of rotation groups of each row. -/
namespace Classification.General.PreFast.Prices
open Sync FastGraph
variable {b g h L n u K W B J i d m j e k r : Nat}

def check (s : Row × List Choice) :=
  s.1.valid && s.2.all (fun x => x.valid s.1)

def listed (r : Obstruction.Row) :=
  book.any (fun s => s.1.base == r.b && s.2.any (fun x => x.period == period r))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem coverage : WideWitness.broad.all (fun row => listed row.1) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
theorem checked : book.all check = true := by
  unfold book
  simp only [List.all_cons, Bool.and_eq_true, List.all_nil]
  repeat' first | apply And.intro | decide +kernel

end Classification.General.PreFast.Prices

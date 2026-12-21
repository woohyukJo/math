import Classification.OctalCellData
namespace Classification.Octal.Cell

def shape (x : Nat) :=
  decide (x+dig x≤ceiling true x) &&
  decide (x+dig x≤ceiling false x) &&
  decide (ceiling false x%7=2*x%7) &&
  decide (ceiling true (x-1)≤ceiling true x) &&
  decide (7≤x → ceiling false (x-7)≤ceiling false x)

def costs (a : Nat) :=
  (List.range 88).all fun k =>
    decide (half a k*6^(a+42)*5^k≤5000*5^(a+42)*6^k) &&
    decide (74≤k → goal≤half a k)

def sorted (a : Nat) :=
  (List.range 127).all fun i => decide (credit a i≤credit a (i+1)) &&
    decide (credit a i<goal → 6≤top a i ∧ top a i<4096)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem shapeAll : (List.range 4096).all shape=true := by decide +kernel

theorem metaCheck : costs 1=true ∧ costs 2=true ∧ sorted 1=true ∧ sorted 2=true ∧
    credit 1 127=goal ∧ credit 2 127=goal ∧ fee 1 88=0 ∧ fee 2 88=0 := by decide +kernel

end Classification.Octal.Cell

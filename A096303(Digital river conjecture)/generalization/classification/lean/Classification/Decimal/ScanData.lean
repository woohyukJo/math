import Classification.Decimal.Track

namespace Classification.Decimal.Envelope
set_option Elab.async false

/-- The greatest argument with the given residue in the previous
    thousand, or zero if there is no previous thousand. -/
def prior (z : Nat) := z-9*((z%1000)/9+1)
def score (z : Nat) := max (z+dig z) (prior z+dig (prior z))

def cut (v c i q : Nat) := v-(v+c+q+8*(i+1))%9
def boundStep (c H i q y : Nat) := score (cut (max H y) c i q)+c-dig i

/-- Check each input and the raw output at the final clock. -/
def run (c H V W : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0,_,_,y => decide (y≤W)
  | n+1,i,q,y => decide (y≤V) && run c H V W n (i+1) (2*q%9) (boundStep c H i q y)

def test (c H V W : Nat) : Bool :=
  [1,2,4,5,7,8].all fun q => run c H V W 10000 0 q H

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

private theorem slow1 : run 1 240 1322 232 10000 0 1 240=true := by decide +kernel

private theorem slow2 : run 1 240 1322 232 10000 0 2 240=true := by decide +kernel

private theorem slow4 : run 1 240 1322 232 10000 0 4 240=true := by decide +kernel

private theorem slow5 : run 1 240 1322 232 10000 0 5 240=true := by decide +kernel

private theorem slow7 : run 1 240 1322 232 10000 0 7 240=true := by decide +kernel

private theorem slow8 : run 1 240 1322 232 10000 0 8 240=true := by decide +kernel

theorem slow : test 1 240 1322 232=true := by
  simp only [test,List.all_cons,List.all_nil,slow1,slow2,slow4,slow5,slow7,slow8,Bool.and_true]

private theorem fast1 : run 2 240 19999 10000 10000 0 1 240=true := by decide +kernel

private theorem fast2 : run 2 240 19999 10000 10000 0 2 240=true := by decide +kernel

private theorem fast4 : run 2 240 19999 10000 10000 0 4 240=true := by decide +kernel

private theorem fast5 : run 2 240 19999 10000 10000 0 5 240=true := by decide +kernel

private theorem fast7 : run 2 240 19999 10000 10000 0 7 240=true := by decide +kernel

private theorem fast8 : run 2 240 19999 10000 10000 0 8 240=true := by decide +kernel

theorem fast : test 2 240 19999 10000=true := by
  simp only [test,List.all_cons,List.all_nil,fast1,fast2,fast4,fast5,fast7,fast8,Bool.and_true]

end Classification.Decimal.Envelope

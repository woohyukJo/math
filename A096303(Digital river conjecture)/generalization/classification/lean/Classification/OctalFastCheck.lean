import Classification.OctalRestartCheck

namespace Classification.Octal.Fast

/-- Extra clocks allowed at each aligned target, depending on the
    comparison cycle. -/
def delay (a : Nat) := if a=1 then 4 else 2

/-- q is the physical phase, i-3-x modulo 7. Round the lower
    bound up to this phase and minimize over the following 28 units.
    On reaching 512 the position prefix no longer needs to fit. -/
def test : Nat → Nat → Nat → Nat → Bool
  | 0,_,_,x => decide (512≤x)
  | n+1,i,q,x =>
    let v := Restart.round 3 q i x
    let gain := Restart.least v 4+4
    decide (512≤x) || (decide (dig i≤gain) &&
      test n (i+1) (2*q%7) (gain-dig i))

def table (a : Nat) :=
  (List.range (delay a+1)).all fun i =>
    (if a=1 then [3,5,6] else [1,2,4]).all fun q =>
      test (64+delay a-i) i q 0

set_option maxHeartbeats 2000000 in
theorem checked : table 1=true ∧ table 2=true := by decide +kernel

end Classification.Octal.Fast

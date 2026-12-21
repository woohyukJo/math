import Classification.OctalRestartCheck

namespace Classification.Octal.Early

/-- Away from the next 512-boundary the first admissible height
    suffices. Close to it, inspect all six candidates. -/
def bottom (z : Nat) :=
  if z%512+35<512 then z+dig z else Restart.least z 5

/-- q is the physical phase, so the addition coefficient 3
    corresponds to the shift parameter 2 in Restart.round. -/
def check (T : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0,_,_,x => decide (T≤x)
  | n+1,i,q,x =>
    let z := Restart.round 2 q i x
    let gain := bottom z+3
    decide (T≤x) ||
      (decide (dig i≤gain) && check T n (i+1) (2*q%7) (gain-dig i))

def triple (T N : Nat) :=
  [3,5,6].all fun q => check T (N-3) 3 q 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem testFour : triple 4096 898=true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem testFive : triple 32768 7171=true := by decide +kernel

end Classification.Octal.Early

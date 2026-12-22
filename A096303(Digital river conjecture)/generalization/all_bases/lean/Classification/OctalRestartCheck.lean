import Classification.OctalCheck

namespace Classification.Octal.Restart

def target (i : Nat) := 64*((i+63)/64)
def round (a q i x : Nat) := x+(i+6*(x+a+q))%7

def least (z : Nat) : Nat → Nat
  | 0 => z+dig z
  | n+1 =>
    let v := z+7*(n+1)
    min (least z n) (v+dig v)

/-- A ceiling on the clock, not on the starting height.
    Stop as soon as the aligned lower theorem can take over. -/
def check (a : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0,i,_,x => decide (target i≤x)
  | n+1,i,q,x =>
    let z := round a q i x
    let gain := least z 4+a+1
    decide (target i≤x) ||
      (decide (dig i≤gain) && check a n (i+1) (2*q%7) (gain-dig i))

def table (a : Nat) :=
  [64,65].all fun i => (if a=1 then [3,5,6] else [1,2,4]).all
    fun q => check a (545-i) i q 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : table 1=true ∧ table 2=true := by decide +kernel

end Classification.Octal.Restart

import Classification.OctalCheck

namespace Classification.Octal.Lag.Upper

/-- For a lower input in the same residue, use monotonicity in
    the current 512-block and a digit sum cap of 42 farther back. -/
def ceiling (z : Nat) := max (z+dig z+z/32768) (z-z%512+42)

def step (i q y : Nat) := ceiling (y-(y+3+q+6*(i+1))%7)+3-dig i

def scan (H V W : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0,_,_,y => decide (y≤W)
  | n+1,i,q,y => decide (y≤V) && scan H V W n (i+1) (2*q%7) (step i q (max H y))

def check (N H V W : Nat) :=
  [1,2,4].all fun q => scan H V W N 0 q H

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem smallCheck : check 3584 3584 28672 28672=true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem startCheck : check 8192 28672 65606 65600=true := by decide +kernel

set_option maxRecDepth 4096 in
theorem tileCheck : check 512 64 4096 4096=true := by decide +kernel

end Classification.Octal.Lag.Upper

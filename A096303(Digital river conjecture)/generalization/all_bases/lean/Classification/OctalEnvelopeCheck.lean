import Classification.OctalCheck
namespace Classification.Octal.Envelope

/-- The last input in the same residue class below the current
    512-block. Zero is harmless when there is no preceding block. -/
def prior (z : Nat) := z-7*((z%512)/7+1)
def score (z : Nat) := max (z+dig z) (prior z+dig (prior z))

/-- q is the physical phase, the negative of the comparison phase. -/
def cut (v c i q : Nat) := v-(v+c+q+6*(i+1))%7
def boundStep (c H i q y : Nat) := score (cut (max H y) c i q)+c-dig i

/-- Check the peak at each input and the raw output on the final step. -/
def run (c H V W : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0,_,_,y => decide (y≤W)
  | n+1,i,q,y => decide (y≤V) && run c H V W n (i+1) (2*q%7) (boundStep c H i q y)

def test (a c H V W : Nat) : Bool :=
  (if a=1 then [3,5,6] else [1,2,4]).all fun q => run c H V W 4096 0 q H

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem slow : test 1 0 140 1200 133=true ∧ test 2 1 140 1200 133=true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem fast : test 1 1 120 8191 4095=true ∧ test 2 2 120 8191 4095=true := by
  decide +kernel

end Classification.Octal.Envelope

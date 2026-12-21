import Init

namespace Classification.Octal.Ascend

/-- a selects the comparison cycle. The actual coefficient c is
    either a or a+1. A negative exit is permitted only at a positive
    boundary where at least K digit weight is available. -/
def allowed (a c i x : Nat) : Bool :=
  let r := (i+1+6*(x+c))%7
  if a=1 then r==3 || r==5 || r==6 else r==1 || r==2 || r==4

def sum (x : Nat) := x%8+x/8
def threshold (i : Nat) := if i≤9 then 4 else 12

def canReturn (K c t r : Nat) : Bool :=
  decide (14≤K) && decide (t+1≤17) && decide (r<64) &&
  decide (r+sum r+sum t+2+threshold (t+1)≤K+c)

/-- Stop at the first exit or at clock 64. -/
def inspect (c K : Nat) : Nat → Nat → Nat → Bool
  | 0,_,x => decide (64≤x)
  | n+1,i,x =>
    if 64≤x then true
    else if sum i≤x+sum x+c then inspect c K n (i+1) (x+sum x+c-sum i)
    else canReturn K c (i+1) (sum i-(x+sum x+c)-1)

def weight (a c i x : Nat) :=
  if threshold i≤x ∨ i≤1 ∨ (i=2 ∧ c=a+1) then 0
  else if i≤3 then 14 else 21

def table (a c : Nat) : Bool :=
  (List.range 18).all fun i => (List.range 19).all fun x =>
    !(allowed a c i x && decide (i≤9 ∨ threshold i≤x)) ||
      inspect c (weight a c i x) (64-i) i x

set_option maxHeartbeats 3000000 in
theorem tables : table 1 1=true ∧ table 1 2=true ∧ table 2 2=true ∧ table 2 3=true := by
  decide +kernel

end Classification.Octal.Ascend

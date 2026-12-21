import Classification.OctalCheck
namespace Classification.Octal.Ascend

def fullRow (q : Nat) := 8*q+dig q+14

def cap (x : Nat) :=
  max (x+dig x) (max (fullRow (x/8-1)) (max (fullRow (x/8-2)) (fullRow (x/8-3))))

def revCheck (H V loss : Nat) : Nat → Nat → Bool
  | 0,y => decide (y≤V)
  | i+1,y => decide (y≤V) && revCheck H V loss i (max H (cap y-(dig i+loss)))

def afterCheck (K : Nat) : Nat → Nat → Nat → Bool
  | 0,_,_ => false
  | n+1,i,y => decide (y<1024) &&
    (decide (cap y+dig i<K) || afterCheck K n (i+1) (cap y+dig i-K))

def group (lo hi V : Nat) := revCheck hi V 1 512 V && afterCheck lo 9 0 V

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem groups : group 28 63 105=true ∧ group 70 126 226=true ∧
    group 133 350 609=true ∧ group 357 511 674=true ∧
    revCheck 64 162 0 512 162=true ∧ revCheck 512 740 0 512 740=true := by decide +kernel

end Classification.Octal.Ascend

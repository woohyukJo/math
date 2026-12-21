import Classification.Decimal.Scale

namespace Classification.Decimal

def valid (i z : Nat) : Bool := decide (i≤2000) && decide (z<100000)

def after : Nat → Nat → Nat → Bool
  | 0,i,z => valid i z && i==1559 && z==8893
  | k+1,i,z =>
    let v := z+dig (9*i)+dig z
    valid i z && decide (47≤v) && after k (i+3) (v-47)

def before (k : Nat) : Nat → Nat → Nat → Bool
  | 0,i,z => after k i z
  | m+1,i,z =>
    let v := z+dig (9*i)+dig z
    valid i z && decide (4+dig m≤v) && before k m (i+1) (v-(4+dig m))

/-- Residuals relative to the three successive powers are stored
    with a bias of 100. A borrow changes the reference position. -/
def weight (r : Nat) := if r=0 then 1 else if r=1 then 3 else 7
def bump (r : Nat) := if r=0 then 160 else if r=1 then 68 else 378
def region (r x : Nat) := if x<100 then r+1 else r
def gain (r x : Nat) :=
  if x<100 then x+bump r+weight r-1 else x+weight r+dig (x-100)
def loss (m x : Nat) := 2+dig m+(if x<100 then dig (99-x) else 0)

def initial (k : Nat) : Nat → Nat → Nat → Bool
  | 0,_,_ => false
  | m+1,r,x =>
    let y := gain r x-loss m x
    decide (r<3) && decide (x<100000) && decide (loss m x≤gain r x) &&
      (if region r x=3 then decide (100≤y) && before k m 0 (y-100)
       else initial k m (region r x) y)

def test (t w z k : Nat) : Bool :=
  decide (2≤t) && decide (t<100000) && decide (w<100000) &&
  (z+3+w+dig w+dig t==206) && initial k (t-1) 0 (z+100)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem checks : test 672 0 188 326=true ∧
    test 742 3 184 299=true ∧
    test 744 10 177 297=true ∧
    test 746 16 163 294=true ∧
    test 747 3 179 295=true ∧
    test 762 6 176 292=true := by
  decide +kernel

end Classification.Decimal

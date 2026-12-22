import Init

namespace Classification.Octal

/-- Store x+2100 in the first coordinate, to keep the small checker
    entirely in the naturals. The correction K is S+1. -/
structure Data where
  a : Nat
  hi : Nat
  lo : Nat
  slope : Nat
  K : Nat
  extra : Nat
  loss : Nat
  initial : Nat
  rem : Nat
  goalX : Nat
  goalZ : Nat

def first : Data := ⟨1,7,2,1,0,3,6,1778,148,2103,622⟩
def second : Data := ⟨2,5,3,2,11,4,7,60,284,2121,10298⟩

def dig (x : Nat) := x%8+x/8%8+x/64%8+x/512%8+x/4096%8
def speed (p : Data) (x : Nat) := if x<2100 then p.hi else p.lo
def add (p : Data) (x z : Nat) := dig z+p.K+
  (if x<2100 then 7*p.extra else dig (7*(x-2100)))
def sub (x : Nat) := if x<2100 then 2+dig (7*(2100-x)-1) else 1
def valid (x z : Nat) : Bool := x≤2200 && z<32768

def after (p : Data) : Nat → Nat → Nat → Bool
  | 0,x,z => valid x z && x==p.goalX && z==p.goalZ
  | k+1,x,z =>
    let v := z+add p x z
    let cost := sub x+p.loss
    valid x z && decide (cost≤v) && after p k (x+speed p x+p.slope) (v-cost)

def before (p : Data) (k : Nat) : Nat → Nat → Nat → Bool
  | 0,x,z => after p k x z
  | m+1,x,z =>
    let v := z+add p x z
    let cost := sub x+p.a+dig m
    valid x z && decide (cost≤v) && before p k m (x+speed p x) (v-cost)

def test (p : Data) (t w z k : Nat) : Bool :=
  decide (2≤t) && decide (t<32768) && decide (w<32768) &&
  (z+p.a+1+w+dig w+dig t==p.rem) && before p k (t-1) p.initial z

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem checks1 : test first 39 5 125 8=true ∧ test first 44 7 123 3=true ∧
    test first 47 3 128 1=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem checks2 : test second 378 5 257 26=true ∧ test second 405 12 251 7=true ∧
    test second 416 2 267 0=true := by decide +kernel

end Classification.Octal

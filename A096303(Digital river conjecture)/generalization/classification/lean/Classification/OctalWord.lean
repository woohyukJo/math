import Classification.OctalCheck

namespace Classification.Octal.Window

/-- Last two 4096-blocks. Local state x represents the comparison
    value P-12288+x and local time i represents P-8192+i. -/
def endpoint (a i x : Nat) : Bool :=
  if a=1 then (i==8153 && x==12293) || (i==8148 && x==12295) || (i==8145 && x==12291)
  else (i==7814 && x==12293) || (i==7787 && x==12300) || (i==7776 && x==12290)

def credit (a x : Nat) := x+dig (if x<4096 then x else x-4096)+a
def cost (i x : Nat) := dig i + (if x<4096 then 1 else 0)

def run (a : Nat) (endTest : Nat → Nat → Bool) : Nat → Nat → Nat → Bool
  | 0,i,x => endTest i x
  | n+1,i,x =>
    if x<12288 then
      decide (cost i x≤credit a x) && run a endTest n (i+1) (credit a x-cost i x)
    else endTest i x

def phase (a r : Nat) : Bool :=
  let q := (110+a-r)%7
  if a=1 then q==1 || q==2 || q==4 else q==3 || q==5 || q==6

def at64 (a : Nat) :=
  if a=1 then [4143,4147,4148,4211,4213,4217] else [4150,4151,4213,4218,4277,4281,4346,4386]
def at512 (a : Nat) :=
  if a=1 then [4581,4582,4584] else [4596,4598,4599,4690]
def at4096 (a : Nat) :=
  if a=1 then [8144,8161,8166] else [8166,8175,8183]

def arrives (t : Nat) (allowed : List Nat) (i x : Nat) : Bool := i==t && decide (x∈allowed)
def batch (a : Nat) : Bool :=
  ((List.range 106).all fun r =>
    !phase a r || run a (arrives 64 (at64 a)) 64 0 (4095-r)) &&
  ((at64 a).all fun x => run a (arrives 512 (at512 a)) 448 64 x) &&
  ((at512 a).all fun x => run a (arrives 4096 (at4096 a)) 3584 512 x) &&
  ((at4096 a).all fun x => run a (endpoint a) 4096 4096 x)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem firstChecked : batch 1=true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem secondChecked : batch 2=true := by decide +kernel

end Classification.Octal.Window

import Classification.Decimal.Scale

namespace Classification.Decimal.Window

def credit (x : Nat) := x+2+(if x<10000 then 35 else dig (x-10000))
def cost (i x : Nat) := dig i+(if x<10000 then dig (9999-x) else 0)

def endpoint (i x : Nat) : Bool :=
  (i+672==10000 && x==20000) ||
  (i+742==10000 && x==20003) ||
  (i+744==10000 && x==20010) ||
  (i+746==10000 && x==20016) ||
  (i+747==10000 && x==20003) ||
  (i+762==10000 && x==20006)

def run (f : Nat → Nat → Bool) : Nat → Nat → Nat → Bool
  | 0,i,x => f i x
  | n+1,i,x =>
    if x<20000 then
      decide (cost i x≤credit x) && run f n (i+1) (credit x-cost i x)
    else f i x

def arrives (t : Nat) (v : List Nat) (i x : Nat) : Bool :=
  i==t && decide (x∈v)

def eligible (x : Nat) := x%3≠0

end Classification.Decimal.Window

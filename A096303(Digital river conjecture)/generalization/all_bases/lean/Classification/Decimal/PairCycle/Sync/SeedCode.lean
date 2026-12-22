import Classification.Decimal.PairCycle.Sort.Result

namespace Classification.Decimal.PairCycle.Sync

/-- A signed state y is encoded by 5000+y. Code zero is absorbing. -/
def code (j r : Nat) :=
  if r=0 ∨ 50000≤r then 0
  else if 5000≤r then r+dig (r-5000)+1-dig j
  else r+9999-dig (4999-r)-dig j

/-- Emit a value as soon as the next one differs. The kernel can
    check each output without first unfolding the whole input. -/
def collect (j prev : Nat) : List Nat → List Nat
  | [] => [prev]
  | r::xs =>
    let v := code j r
    if prev=v then collect j v xs else prev::collect j v xs

def image (j : Nat) : List Nat → List Nat
  | [] => []
  | r::xs => collect j (code j r) xs

def run : Nat → Nat → List Nat → List Nat
  | 0,_,xs => xs
  | n+1,t,xs => run n (t-1) (image (t-1) xs)

def starts := (List.range 2059).map fun r => 2+9*r

theorem runAdd (m n t : Nat) (xs : List Nat) :
    run (m+n) t xs=run n (t-m) (run m t xs) := by
  induction m generalizing t xs with
  | zero => rw [Nat.zero_add,Nat.sub_zero,run]
  | succ m ih =>
    rw [Nat.succ_add,run,ih,show run (m+1) t xs=run m (t-1) (image (t-1) xs) by rw [run],show t-1-m=t-(m+1) by omega]

end Classification.Decimal.PairCycle.Sync

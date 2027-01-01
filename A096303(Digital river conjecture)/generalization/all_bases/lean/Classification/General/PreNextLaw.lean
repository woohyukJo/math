import Classification.General.PreTag

/-! Local comparison at the next price. Subtracting a simple
spatial pivot changes its digit weight by minus one on a borrow.
The digit sum of the clock is always evaluated before the update. -/
namespace Classification.General.PreNext

def step (b m a t : Nat) (z : Int) : Int :=
  if 0 ≤ z then Chart.positive b a t z.toNat
  else z+↑((b-1)*m : Nat)-1-↑(digits b (-1-z).toNat)+↑a-↑(digits b t)

def Run (b m a u : Nat) (x : Nat → Int) : Prop :=
  ∀ t, t < u → x (t+1)=step b m a t (x t)

/-- A first cell may carry the parent's signed order n+1. The
interior cells have signed order n. A bounded miss at the deadline
is more than enough for the terminal inequality. -/
def Lower (b a : Nat) (allow : Int → Prop) (n : Nat) : Prop :=
  ∀ {m : Nat} {p : Int} {x : Nat → Int},
    (m=n ∨ m=n+1) → allow p → Chart.Normal b a ⟨0,x 0⟩ p →
    -(3:Int)*↑((b-1)*m : Nat) ≤ 2*x 0 → x 0 ≤ ↑(n*n : Nat) →
    Run b m a (b^(n-1)) x → (∀ t, t < b^(n-1) → x t < ↑(b^n : Nat)) →
      2*((↑(b^n : Nat):Int)-x (b^(n-1))) ≤ 3*↑((b-1)*n : Nat)

end Classification.General.PreNext

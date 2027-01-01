import Classification.General.PreObserve

/-! The delayed input and small-entry endpoint alternative in
FastDelay (3)–(4). The price g is only a lower bound for the cost
of a realized speed-b line. It need not be attained. -/
namespace Classification.General.PreTerminal

def Delay (b : Nat) (g : Int) (allow : Int → Prop) : Prop :=
  ∃ N, ∀ k ≥ N, ∀ {lo hi : Nat} {x : Nat → Nat} {p : Int},
    b^k ≤ lo → lo ≤ hi → hi ≤ b^(k+1) → 10*x lo ≤ 3*b^(k+1) →
      ExactPortion b g lo hi x → allow p → PortionPhase b g lo hi x p →
      10*x hi ≤ 3*b*b^(k+1)

def Alternative (b : Nat) (g : Int) (allow : Int → Prop) (k : Nat) : Prop :=
  ∀ {q lo : Nat} {x : Nat → Nat} {p : Int},
    b-1 ≤ q → q ≤ b → lo ≤ q*b^k → 20*x lo ≤ b^(k+1) →
    ExactPortion b g lo (q*b^k) x → allow p → PortionPhase b g lo (q*b^k) x p →
      10*x (q*b^k) ≤ (20+3*b)*b^(k+1) ∨ (b-4)*b^(k+1) ≤ x (q*b^k)

end Classification.General.PreTerminal

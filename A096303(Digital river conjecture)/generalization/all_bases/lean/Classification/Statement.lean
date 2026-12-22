import Init
namespace Classification

/-- The sum of the base-b digits. Values at b < 2 are unused. -/
def digits (b n : Nat) : Nat :=
  if _h : 2≤b ∧ 0<n then digits b (n/b) + n%b else 0
decreasing_by exact Nat.div_lt_self _h.2 _h.1

def step (b d x : Nat) := x+digits b x+d

/-- Iterate from the starting point x for n steps. -/
def term (b d x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => step b d (term b d x n)

def Permitted (d x : Nat) := 0<d ∨ 0<x
def Meet (b d x y : Nat) := ∃ i j, term b d x i=term b d y j
def Universal (b d : Nat) := ∀ x y, Permitted d x → Permitted d y → Meet b d x y

def Statement := ∀ b≥2, ∀ d, Universal b d ↔ ∃ a : Nat, b=2^a+1

end Classification

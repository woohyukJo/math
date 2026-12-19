/-
  # The statement (OEIS A096303, binary digital rivers)

  This file states the theorem and nothing else: no proofs, no imports beyond Lean core.
  It is meant to be read on its own; `Main.lean` proves `A096303.Statement`.

  `s₂(n)` is the number of ones in the binary expansion of `n`, and `F(n) = n + s₂(n)`.
  The *river* of `n` is the orbit `n, F(n), F(F(n)), …`. Two rivers *meet* when they share a
  point. The claim: every river starting at `n ≥ 1` meets the river of `1`.
-/

namespace A096303

/-- Binary digit sum `s₂(n)`. -/
def s2 (n : Nat) : Nat :=
  if n = 0 then 0 else n % 2 + s2 (n / 2)
decreasing_by omega

/-- One step of the river: `F(n) = n + s₂(n)`. -/
def F (n : Nat) : Nat := n + s2 n

/-- `Fpow k x = F^k(x)`, the `k`-th point of the river of `x`. -/
def Fpow : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => Fpow k (F x)

/-- The rivers of `a` and `b` meet: `F^i(a) = F^j(b)` for some `i, j`. -/
def Meet (a b : Nat) : Prop := ∃ i j : Nat, Fpow i a = Fpow j b

/-- **Theorem.** Every river starting at `n ≥ 1` meets the river of `1`. -/
def Statement : Prop := ∀ n : Nat, 1 ≤ n → Meet n 1

end A096303

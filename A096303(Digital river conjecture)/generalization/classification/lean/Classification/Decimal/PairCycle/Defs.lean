import Classification.Decimal.Units

namespace Classification.Decimal.PairCycle
open Ascend

/-- Three clock comparisons for the two-cycle modulo nine. -/
def Mode (c p : Nat) := (c=0 ∧ p=6) ∨ (c=1 ∧ (p=3 ∨ p=6))

def Tag (c p i x : Nat) :=
  (x+c+8*(i+1))%9=if i%2=0 then p else 9-p

/-- At clock C-j, the height is C-1-x, with C divisible by 100. -/
def Deficit (c p j x : Nat) :=
  (j+c+8*(x+2))%9=if j%2=0 then p else 9-p

def Ready (c p i x : Nat) :=
  i+1≤x+c ∧ (c=0 → i%10≤2) ∧ (c=1 → p=6 → i≤2 ∨ 8≤i)

def Limit (m : Nat) := if m≤13 then 10 else 21
def Cap (m : Nat) := if m=2 then 36 else if m=3 then 90 else if m≤13 then 180
  else if m≤111 then 1839 else 12*(9*m)

/-- Dips below an aligned boundary are measured in the previous
    suffix. The first positive return may be delayed. -/
def Boundary (C m : Nat) :=
  2≤m ∧ 10^m ∣ C ∧ 0<C ∧ D.s (C-1)+1=D.s C+9*m

variable {c p i x j y C m : Nat}

theorem Tag.shift (align : 100 ∣ C) (h : Tag c p (C+i) (C+x)) :
    Tag c p i x := by
  unfold Tag at *
  split at h <;> split <;> omega

theorem Tag.step (a : Mode c p) (h : Tag c p i x) (step : y+D.s i=x+D.s x+c) :
    Tag c p (i+1) y := by
  have := residue i
  have := residue x
  unfold Tag at *
  unfold Mode at a
  split at h <;> split <;> omega

theorem Tag.path (a : Mode c p) (h : Tag c p i x) (q : Path c i x j y) : Tag c p j y := by
  induction q with
  | refl => exact h
  | step e _ ih => exact ih (h.step a e)

end Classification.Decimal.PairCycle

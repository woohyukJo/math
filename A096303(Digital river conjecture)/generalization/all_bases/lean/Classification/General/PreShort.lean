import Classification.General.PreTerminal
import Classification.General.PreMark

/-! The short words of LastReset §2. Here L is the short reset height
and the local clock runs from zero through b^l. -/
namespace Classification.General.PreShort

open Matched
open LinePortion (Realizes)

abbrev length (b l : Nat) := b^l
def pivot (b l : Nat) := (b-9)*b^l

def step (b l g q L t x : Nat) : Int :=
  if x < pivot b l then Chart.positive b (↑g+q) t x
  else Chart.positive b (↑g+q) t (x-pivot b l) + ↑L

structure Word (b l g q L : Nat) (allow : Int → Prop) (x : Nat → Nat) : Prop where
  move : ∀ t, t < b^l → (x (t+1) : Int) = step b l g q L t (x t)
  phase : ∃ p, allow p ∧ PortionPhase b (↑g+q) 0 (b^l) x p

def Retained (b l : Nat) (x : Nat → Nat) : Prop :=
  ∀ t, t ≤ b^l → b^l ≤ 1000*x t

/-- It suffices to exclude a miss lasting until the last input.
No passage estimate is used from an arbitrary intermediate clock. -/
def Force (b l g q : Nat) (allow : Int → Prop) : Prop :=
  ∀ {s : Nat} {x : Nat → Nat} {p : Int}, s ≤ 1 → b^l ≤ 1000*x s →
    ExactPortion b (↑g+q) s (b^l) x → allow p → PortionPhase b (↑g+q) s (b^l) x p →
    (∀ t, s ≤ t → t < b^l → x t < pivot b l) → False

structure Input (b g K : Nat) (d : Int) (allow : Int → Prop) : Prop where
  base : 128 ≤ b
  top : b ≤ 256
  low : 6 ≤ g
  high : g ≤ (b+1)/2+3
  below : d ≤ g
  span : 5*((g : Int)-d) ≤ 3*(b : Int)
  peak : LinearPeak b d K allow
  speed : ∀ c, Realizes b c 1 allow → (g : Int) ≤ c
  rot : ∀ k, 8 ≤ k → Rotates (b^k) allow
  pass : Physical.Pre.Fast b g allow

variable {b l g q L K s t : Nat} {allow : Int → Prop} {x : Nat → Nat} {d : Int}

theorem Word.ordinary (word : Word b l g q L allow x) (finish : t ≤ b^l)
    (small : ∀ j, s ≤ j → j < t → x j < pivot b l) :
    ExactPortion b (↑g+q) s t x := by
  intro j hj hj'
  rw [word.move j (by omega),step,if_pos (small j hj hj')]

theorem Word.hit (word : Word b l g q L allow x) (force : Force b l g q allow)
    (early : s ≤ 1) (start : b^l ≤ 1000*x s) :
    ∃ t, s ≤ t ∧ t < b^l ∧ pivot b l ≤ x t := by
  apply Classical.byContradiction
  intro missed
  have small (j : Nat) (hj : s ≤ j) (last : j < b^l) : x j < pivot b l :=
    Nat.lt_of_not_ge fun h => missed ⟨j,hj,last,h⟩
  obtain ⟨p,ok,phase⟩ := word.phase
  exact force early start (word.ordinary (Nat.le_refl _) small) ok
    (phase.restrict (Nat.zero_le _) (Nat.le_refl _)) small

end Classification.General.PreShort

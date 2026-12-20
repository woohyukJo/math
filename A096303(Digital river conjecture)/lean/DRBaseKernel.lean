/-
  A096303, base scale `K = 4096`: kernel propagation of sets of states of eq. `signed`
  (`e = 0`). A set is a list without repetitions, kept with a bitset `Nat` of the codes
  `encI y`; one step maps every element and drops repeats. Only computation here; the
  soundness is `DRBaseSound`.
-/
import DRKernel

namespace DR
namespace Cand

/-- An injective code `Int → Nat`. -/
def encI (y : Int) : Nat := if 0 ≤ y then 2 * y.toNat else 2 * (-y).toNat - 1

/-- Eq. `signed` at `K = 4096`, `e = 0`, through `s2c`. -/
def sstepc (t : Nat) (y : Int) : Int :=
  if 0 ≤ y then y + (s2c y.toNat : Int) - (s2c (t - 1) : Int)
  else y + 4096 - (s2c (-1 - y).toNat : Int) - (s2c (t - 1) : Int)

def insc (acc : List Int × Nat) (y : Int) : List Int × Nat :=
  if acc.2.testBit (encI y) then acc else (y :: acc.1, acc.2 ||| 2 ^ encI y)

/-- One step on a list, without repeats. -/
def stepSet (t : Nat) (L : List Int) : List Int :=
  (L.foldl (fun acc y => insc acc (sstepc t y)) ([], 0)).1

/-- `n` steps at clocks `t, t − 1, …`; the match forces the list at every step. -/
def segc : Nat → Nat → List Int → List Int
  | _, 0, L => L
  | t, n + 1, L => match stepSet t L with
    | [] => []
    | a :: l => segc (t - 1) n (a :: l)

def memc (y : Int) : List Int → Bool
  | [] => false
  | a :: l => decide (y = a) || memc y l

def allIn (L M : List Int) : Bool := L.all (fun y => memc y M)

/-- A window of `n` consecutive starts from `a − 2048`. -/
def winA (a n : Nat) : List Int := (List.range n).map (fun i : Nat => (i : Int) + a - 2048)

end Cand
end DR

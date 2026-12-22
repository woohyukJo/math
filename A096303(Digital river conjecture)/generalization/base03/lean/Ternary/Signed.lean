import Ternary.Reduction

namespace Ternary

theorem small (n : Nat) (hn : n < 3) : s n = n := by
  simpa [s_zero] using s_trit 0 n hn

theorem block (j k x : Nat) (hx : x < 3^k) :
    s ((j+1)*3^k-1-x) + s x = s j + 2*k := by
  rw [Nat.succ_mul, show j*3^k+3^k-1-x = j*3^k+(3^k-1-x) by omega,
      s_prefix j k _ (by omega)]
  have := s_compl k x hx
  omega

/-- The three complement identities in §6, including the two preparatory intervals. -/
theorem doubleBlock (k x : Nat) (hx : x < 2*3^k) :
    s (2*3^k-1-x) + s x = 2*k+1 ∧
    s (3*3^k-1-x) + s x = 2*k+2 ∧
    s (5*3^k-1-x) + s x = 2*k+2 := by
  have h1 := small 1 (by decide)
  have h2 := small 2 (by decide)
  have h3 : s 3 = 1 := (s_mul_three 1).trans h1
  have h4 : s 4 = 2 := by change s (3*1+1) = 2; rw [s_mul_three_add_one,h1]
  by_cases hl : x < 3^k
  · have b := block 1 k x hl
    have c := block 2 k x hl
    have d := block 4 k x hl
    simp only [Nat.reduceAdd] at b c d
    omega
  let i := x - 3^k
  have hi : i < 3^k := by unfold i; omega
  have sx : s x = 1 + s i := by
    have h := s_prefix 1 k i hi
    rw [h1, Nat.one_mul, show 3^k+i = x by unfold i; omega] at h
    exact h
  have b := block 0 k i hi
  have c := block 1 k i hi
  have d := block 3 k i hi
  rw [s_zero] at b
  rw [show 2*3^k-1-x = (0+1)*3^k-1-i by unfold i; omega,
      show 3*3^k-1-x = (1+1)*3^k-1-i by unfold i; omega,
      show 5*3^k-1-x = (3+1)*3^k-1-i by unfold i; omega]
  omega

theorem translated (k x : Nat) (hx : x < 2*3^k) :
    s (3^k+x) = 1+s x := by
  by_cases hl : x < 3^k
  · simpa [small 1 (by decide)] using s_prefix 1 k x hl
  have h : x-3^k < 3^k := by omega
  have a := s_prefix 1 k _ h
  have b := s_prefix 2 k _ h
  rw [small 1 (by decide), show 1*3^k+(x-3^k) = x by omega] at a
  rw [small 2 (by decide), show 2*3^k+(x-3^k) = 3^k+x by omega] at b
  omega

def U (K : Nat) := 3^(K/4)
def W (K : Nat) := 3^(K/10)
def Within (K : Nat) (y : Int) := -(W K : Int) ≤ y ∧ y ≤ W K

/-- Index i denotes t-1 in the paper. -/
def update (K e i : Nat) (y : Int) : Int :=
  if 0 ≤ y then y + s y.toNat - s i
  else y + K - s (-1-y).toNat - s (i+e)

/-- From time a+n down to a. -/
def run (K e a : Nat) : Nat → Int → Int
  | 0, y => y
  | n+1, y => run K e a n (update K e (a+n) y)

theorem splitRun (K e a n m : Nat) (y : Int) :
    run K e a (n+m) y = run K e a n (run K e (a+n) m y) := by
  induction m generalizing y with
  | zero => rfl
  | succ m ih =>
    rw [← Nat.add_assoc, run, ih, run, Nat.add_assoc]

def Collapse (K e : Nat) := ∃ v, ∀ y, Within K y → run K e 0 (U K) y = v

/-- The translated update at t = 2P/3 + i + 1. -/
theorem exactStep (K e k i : Nat) (hk : 1 ≤ k) (hi : i < 3^(k-1))
    (z : Int) (hl : -(3^k : Nat) ≤ z) (hu : z < (3^k : Nat)) :
    update K e (2*3^(k-1)+i) ((2*3^k : Nat)+z) =
      (2*3^k : Nat) + update (2*k-1) 0 i z := by
  have h := s_prefix 2 (k-1) i hi
  rw [small 2 (by decide)] at h
  unfold update
  rw [if_pos (by omega : 0 ≤ (2*3^k : Nat)+z)]
  split
  · have b := s_prefix 2 k z.toNat (by omega)
    rw [small 2 (by decide)] at b
    rw [show ((2*3^k : Nat)+z).toNat = 2*3^k+z.toNat by omega,b,h]
    omega
  · have b := (doubleBlock k (-1-z).toNat (by omega)).1
    rw [show ((2*3^k : Nat)+z).toNat = 2*3^k-1-(-1-z).toNat by omega,h, Nat.add_zero]
    omega

end Ternary

import Quaternary.Stride.Core
namespace Quaternary.Stride

def Chi (i : Nat) (y : Int) := (1-2*(i:Int)+y)%3=2-(i%2:Nat)

/-- Index i denotes t-1 in the paper. -/
def update (K e i : Nat) (y : Int) : Int :=
  if 0 ≤ y then y + s y.toNat - rho i
  else y + K - s (-1-y).toNat - rho (i+e)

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

def Collapse (K e : Nat) := ∃ v : Int, ∀ y, Within K y → Chi (U K) y → run K e 0 (U K) y = v

theorem chiStep {K e i : Nat} {y : Int} (h : (K+1)%3=(2*e)%3) (c : Chi (i+1) y) :
    Chi i (update K e i y) := by
  unfold Chi update at *
  have ev : (i+1)%2=1-i%2 := by omega
  rw [ev] at c
  split
  · have := digitMod y.toNat
    have := rhoMod i
    omega
  have := digitMod (-1-y).toNat
  have := rhoMod (i+e)
  omega

theorem chiRun {K e a n : Nat} {y : Int} (h : (K+1)%3=(2*e)%3) (c : Chi (a+n) y) :
    Chi a (run K e a n y) := by
  induction n generalizing y with
  | zero => exact c
  | succ n ih =>
    rw [← Nat.add_assoc] at c
    exact ih (chiStep h c)

theorem exactStep (K e k i : Nat) (hk : 1 ≤ k) (hi : i < L k)
    (z : Int) (hl : -(4^k : Nat) ≤ z) (hu : z < (4^k : Nat)) :
    update K e (3*L k+i) ((3*4^k : Nat)+z) =
      (3*4^k : Nat) + update (3*k-1) 0 i z := by
  have h := splitRho hk hi 3
  rw [small 3 (by decide)] at h
  unfold update
  rw [if_pos (by omega : 0 ≤ (3*4^k : Nat)+z)]
  split
  · have b := s_prefix 3 k z.toNat (by omega)
    rw [small 3 (by decide)] at b
    rw [show ((3*4^k : Nat)+z).toNat = 3*4^k+z.toNat by omega,b,h]
    omega
  · have b := (doubleBlock k (-1-z).toNat (by omega)).1
    rw [show ((3*4^k : Nat)+z).toNat = 3*4^k-1-(-1-z).toNat by omega,h, Nat.add_zero]
    omega

end Quaternary.Stride

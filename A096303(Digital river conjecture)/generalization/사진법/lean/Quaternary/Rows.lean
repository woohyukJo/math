import Quaternary.Embedding
import Quaternary.Window
namespace Quaternary

def width (h : Nat) := 4^h * 4^h

theorem driftEntry {h x : Nat} (hh : 12 ≤ h) (hx : x ≤ 3*width h) :
    ∃ y ≤ 4^h+3*h+3, Reaches (drift h) x (3*width h+y) := by
  have ha := linear h (by omega)
  apply entry (Or.inl (by unfold drift; omega)) hx
  intro i hi
  have hd := s_le_of_lt_pow (h+h+1) i (by
    rw [Nat.pow_succ,Nat.pow_add]
    unfold width at hi
    omega)
  unfold drift
  omega

/-- Positive and negative branches at the start of the third block. -/
def firstUpdate (h : Nat) (y : Int) :=
  if 0 ≤ y then y+s y.toNat-3*h else y+3*h-1-s (-1-y).toNat

theorem firstStep (h : Nat) (hh : 12 ≤ h)
    (y : Int) (hl : -(4^h : Nat) ≤ y) (hu : y < (4^h : Nat)) :
    T (drift h) (point h (4^h) y) = point h (4^h-1) (firstUpdate h y) := by
  have ha := linear h (by omega)
  have h3 : s 4 = 1 := (s_mul_four 1).trans (small 1 (by decide))
  have h4 : s 5 = 2 := by
    change s (4*1+1) = 2
    rw [s_mul_four_add_one,small 1 (by decide)]
  have hp : 5*4^h*4^h = (4*4^h+(4^h-1))*4^h+4^h := by
    conv => lhs; rw [show 5*4^h = 4*4^h+(4^h-1)+1 by omega,Nat.succ_mul]
  unfold T point drift firstUpdate
  rw [Nat.sub_self,Nat.add_zero,show 4^h-(4^h-1)=1 by omega,Nat.succ_mul (5*4^h)]
  split
  · rw [show ((5*4^h*4^h : Nat)+y).toNat = 5*4^h*4^h+y.toNat by omega,
        s_prefix _ h _ (by omega),show s (5*4^h) = 2 by simpa [s_zero,h4] using s_prefix 5 h 0 (by omega)]
    omega
  · let w := (-1-y).toNat
    have hw : w < 4^h := by unfold w; omega
    have hc := s_compl h w hw
    have h0 := s_compl h 0 (by omega)
    rw [s_zero,Nat.sub_zero] at h0
    rw [show ((5*4^h*4^h : Nat)+y).toNat = (4*4^h+(4^h-1))*4^h+(4^h-1-w)
        by unfold w; omega,s_prefix _ h _ (by omega),s_prefix 4 h _ (by omega),h3]
    unfold w at *
    omega

/-- A bounded signed trajectory in the final block is a physical trajectory. -/
theorem realize (h : Nat) (hh : 12 ≤ h) (a n : Nat) (hn : a+n < 4^h) (z : Int)
    (hvalid : ∀ i, a < i → i ≤ a+n →
      let y := run (3*h) 1 i (a+n-i) z;
      -(4^h : Nat) ≤ y ∧ y < (4^h : Nat)) :
    iter (T (drift h)) n (point h (a+n) z) = (point h a (run (3*h) 1 a n z)) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc] at hn hvalid ⊢
    have b := hvalid (a+n+1) (by omega) (by omega)
    simp only [Nat.sub_self,run] at b
    have step := rowStep h (a+n) hh hn z b.1 b.2
    rw [run]
    rw [iter,step]
    apply ih (by omega)
    intro i hi hi'
    have g := hvalid i hi (by omega)
    rw [show a+n+1-i=a+n-i+1 by omega,run,Nat.add_sub_of_le hi'] at g
    exact g

/-- The band at the end of the active block. A looser polynomial bound
    avoids introducing the quaternary length function. -/
def Band (h : Nat) (y : Int) :=
  -(4^h : Nat) ≤ y ∧ y < (4^h : Nat) ∧
  -1-((48*h : Nat)^3 : Nat) ≤ y ∧ 2*y ≤ 7*h

def ThroughActive (h : Nat) :=
  ∀ u ≤ 4^h+3*h+3, ∃ y, Band h y ∧
    Reaches (drift h) (3*width h+u) (point h (4^h) y)

def LastBounds (h : Nat) :=
  ∀ y, Band h y → ∀ i, U (3*h) ≤ i → i ≤ 4^h-1 →
    Within (3*h) (run (3*h) 1 i (4^h-1-i) (firstUpdate h y))

end Quaternary

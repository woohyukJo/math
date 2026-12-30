import Classification.General.SimpleLaunch
import Classification.General.LateTail

/-!
Remove the leading time digit on a full signed tail. The final input
of a full-clock exit is nonnegative, so no complement formula at the
far endpoint of the clock is required.
-/
namespace Classification.General.Launch

open Matched

variable {b h q p start stop : Nat} {A : Int} {allow : Int → Prop} {X : Nat → Int}

theorem Free.remove_top (hb : 2 ≤ b) (hh : 1 ≤ h) (hq : q < b)
    (run : Free b h (A+q) allow X (q*b^(h-1)+start) (b^h))
    (rot : Rotates (b^(h-1)) allow) (last : 0 ≤ X (b^h-1)) :
    Free b h A allow (fun t => X (q*b^(h-1)+t)) start (b^h-q*b^(h-1)) := by
  have room : q*b^(h-1) ≤ b^h := by
    have := Nat.mul_le_mul_right (b^(h-1)) (Nat.le_of_lt hq)
    rwa [← Nat.pow_succ', show (h-1).succ=h by omega] at this
  let U := q*b^(h-1)
  have charge : coefficient b (A+q) U 0 = A := by
    rw [coefficient,digits_zero,digits_shift hb,digits_small hb q hq]
    omega
  constructor
  · intro i low high
    exact run.top _ (by omega) (by omega)
  · intro i low high
    have orig := run.normal (B:=0) hb (Nat.dvd_mul_left _ q) rot
      (i:=i) (by omega) (by omega)
    rw [show q*b^(h-1)=U from rfl, charge] at orig
    simpa only [localState,Int.ofNat_zero, Int.sub_zero] using orig
  intro i low high
  dsimp only
  rw [← Nat.add_assoc,run.steps _ (by omega) (by omega)]
  simp only [Chart.raw]
  split
  · rw [Chart.positive,Chart.positive,digits_top hb hh (by omega)]
    omega
  · rename_i neg
    have away : q*b^(h-1)+i+1 < b^h := by
      by_cases eq : q*b^(h-1)+i=b^h-1
      · rw [eq] at neg
        omega
      omega
    rw [Chart.negative,Chart.negative,Nat.add_assoc,digits_top hb hh (by omega)]
    omega

end Classification.General.Launch

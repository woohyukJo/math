import Classification.Six.Signed.Frame
import Classification.Six.Signed.Digits

namespace Classification.Six.Signed

variable {k d a K e V B i : Nat} {y : Nat → Int}

/-- The clock before a tick is positive, and both that clock and the
    preceding integer have small digit sums. -/
private theorem clockInfo (hk : 259≤k)
    (cases : (d=1 ∧ a=2) ∨ (d=5 ∧ (a=6 ∨ a=11))) (time : i<d*6^k) :
    i<a*6^k ∧ R.s (a*6^k-(i+1))+R.s i=5*k+d ∧ R.s (a*6^k-i)≤6*k := by
  have lt := Nat.lt_of_lt_of_le time (Nat.mul_le_mul_right (6^k) (by omega : d≤a))
  have q := wordDigit cases time
  rw [show a*6^k-1-i=a*6^k-(i+1) by omega] at q
  have t := R.addSmall (a*6^k-(i+1)) 1
  rw [show a*6^k-(i+1)+1=a*6^k-i by omega] at t
  exact ⟨lt,q,by omega⟩

theorem interiorStep (hk : 259≤k)
    (cases : (d=1 ∧ a=2) ∨ (d=5 ∧ (a=6 ∨ a=11)))
    (lim : a*6^k≤B) (g : Frame K e (d*6^k) V B y) (time : i<d*6^k)
    {v : Nat} (small : v<d*6^k) (eq : y (a*6^k-i)+(v:Int)+1=(d*6^k:Nat)) :
    y (a*6^k-(i+1))+(v:Int)+R.s v+1+1=(d*6^k:Nat)+(R.s i:Int) := by
  obtain ⟨lt,clock,_⟩ := clockInfo hk cases time
  have val := belowDigit (by omega) small
  have tick := g.tick (a*6^k-(i+1)) (by omega)
  rw [step,Nat.add_sub_cancel,show a*6^k-(i+1)+1=a*6^k-i by omega,
    if_pos (by omega : 0≤y (a*6^k-i)),
    show (y (a*6^k-i)).toNat=d*6^k-1-v by omega] at tick
  omega

/-- An outside input returns at most 15k+1 below the reference
    height, regardless of the sign of that input. -/
theorem restart (hk : 259≤k)
    (cases : (d=1 ∧ a=2) ∨ (d=5 ∧ (a=6 ∨ a=11)))
    (lim : a*6^k≤B) (g : Frame K e (d*6^k) V B y) (time : i<d*6^k)
    (he : e≤1) (par : d*6^k≤K+2)
    (out : y (a*6^k-i)<0 ∨ (d*6^k:Nat)≤y (a*6^k-i)) :
    (d*6^k:Nat)≤y (a*6^k-(i+1))+(15*k:Nat)+1 := by
  obtain ⟨lt,clock,cap⟩ := clockInfo hk cases time
  have tick := g.tick (a*6^k-(i+1)) (by omega)
  rw [step,Nat.add_sub_cancel,show a*6^k-(i+1)+1=a*6^k-i by omega] at tick
  split at tick
  · omega
  have low := g.low (a*6^k-i) (by omega)
  have digits := Sort.shortDigits (by omega : 96≤k)
    (by omega : (-1-y (a*6^k-i)).toNat≤50*k)
  have := R.addSmall (a*6^k-(i+1)) e
  omega

end Classification.Six.Signed

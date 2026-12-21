import Classification.Lag.Power

namespace Classification.Octal.Lag
open Cell Grid

/-- Split at eight digits. The leading digit of an input below
    4096 A is at most the leading digit of the five-digit index A. -/
theorem tinyGood {A : Nat} (lim : A<8^5) : Good A := by
  intro z lt
  have low : O.s (z%8^8)≤56 := O.lowDigits 8 _ (Nat.mod_lt _ (O.pow_pos _))
  have d : O.s z=O.s (z/8^8)+O.s (z%8^8) := O.splitDigit z 8
  have e : O.s A=O.s (A/4096)+O.s (A%4096) := O.splitDigit A 4
  rw [O.small (z/8^8) (by change _<8;omega)] at d
  rw [O.small (A/4096) (by change _<8;omega)] at e
  omega

variable {X Y T Z : Nat}

def budget (X T Y Z : Nat) : Prop :=
  10020*((quick 4 Z-quick 4 T)*radixSum^2) < 989000*(quick 6 Y-quick 6 X) ∧
  10020*((quick 4 Z-quick 4 T)*radixSum^4) + goal*price 8 (dig (X*64)) <
    goal*((quick 6 Y-quick 6 X)*radixSum^2)

theorem atTwo (lt : X<Y) (lim : Y≤440) (l : T≤Z) (u : Z<4096)
    (price : budget X T Y Z) :
    10020*span (wt 8) (T*8^4) (Z*8^4) <
      goal*span (mass 8) (X*8^2+1) (Y*8^2) := by
  have b := price.2
  rw [quickCorrect (by omega : Z≤8^4),quickCorrect (by omega : T≤8^4),
    quickCorrect (by omega : Y≤8^6),quickCorrect (by omega : X≤8^6)] at b
  rw [← digEq (X*64) (by omega),← wt] at b
  have w := spanScale 4 l (by omega : Z≤8^4)
  have v := spanScale 2 (Nat.le_of_lt lt) (by omega : Y≤8^6)
  have m : span (wt 8) (X*8^2+1) (Y*8^2) ≤ span (mass 8) (X*8^2+1) (Y*8^2) := by
    apply spanMono
    intro t low high
    rw [goodMass (tinyGood (by omega))];exact Nat.le_refl _
  have full := join (wt 8) (Nat.le_succ (X*8^2)) (by omega : X*8^2+1≤Y*8^2)
  rw [show span (wt 8) (X*8^2) (X*8^2+1)=wt 8 (X*64) by
    rw [span,total,show (8:Nat)^2=64 by decide];omega] at full
  change span (wt 8) _ _ = _ at v w
  rw [w]
  rw [← show span (wt 6) X Y=total (wt 6) Y-total (wt 6) X from rfl,
      ← show span (wt 4) T Z=total (wt 4) Z-total (wt 4) T from rfl,← v,full] at b
  rw [Nat.succ_eq_add_one] at b
  unfold goal at *
  omega

end Classification.Octal.Lag

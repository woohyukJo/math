import Classification.Lag.Prepay

namespace Classification.Octal.Lag
open Envelope Grid Cell

/-- The clock interval pays for its 64-step words and the initial
    cell gets a single allowance for the entry height. -/
def Pay (X T H Y Z : Nat) : Prop :=
  10020*((quick 5 Z-quick 5 T)*radixSum^2)+fee 2 H*price 7 (dig X)<
    goal*(quick 7 Y-quick 7 X)

theorem paid {X T H Y Z i j x y : Nat}
    (lt : X<Y) (lim : Y<4096) (time : T≤Z) (stop : Z<32768)
    (priceOK : Pay X T H Y Z) (cap : H<4096)
    (lo : T*64≤i) (hi : j≤Z*64) (small : x≤4096*X+H)
    (enter : 64 ∣ i ∨ x≤4096*X) (tag : Tagged 2 3 0 i x)
    (p : Track 3 0 i x j y) : y<4096*Y := by
  by_cases reached : 4096*Y≤y
  · have crossing := prepaid (by omega : Y≤8^7) small cap enter
      (by omega : j≤8^7) reached tag p
    have good : span (wt 7) X Y≤span (mass 7) X Y := by
      apply spanMono
      intro t _ high
      rw [goodMass (tinyGood (by omega))]
      exact Nat.le_refl _
    have clock := contained (wt 7) lo hi
    have scale := spanScale 2 time (by omega : Z≤8^5)
    change span (wt 7) (T*64) (Z*64)=_ at scale
    rw [scale] at clock
    unfold Pay at priceOK
    rw [quickCorrect (by omega : Z≤8^5),quickCorrect (by omega : T≤8^5),
        quickCorrect (by omega : Y≤8^7),quickCorrect (by omega : X≤8^7),
        ← digEq X (by omega),← wt] at priceOK
    change 10020*(span (wt 5) T Z*radixSum^2)+fee 2 H*wt 7 X<
      goal*span (wt 7) X Y at priceOK
    have budget := Nat.le_trans (Nat.mul_le_mul_left goal good) crossing
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans budget
      (Nat.add_le_add_right (Nat.mul_le_mul_left 10020 clock) _)) priceOK)
  omega

end Classification.Octal.Lag

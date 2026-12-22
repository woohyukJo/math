import Classification.Decimal.PairCycle.Sync.Small
import Classification.Three

namespace Classification

theorem Decimal.signedClocks : Decimal.PairCycle.Sort.Cofinal :=
  Decimal.PairCycle.Sync.cofinal Decimal.PairCycle.Sync.smallFinish

theorem decimalThree (e : Nat) : OneLabel 10 e 9 decLabel 3 :=
  Decimal.PairCycle.Sort.pair Decimal.signedClocks e

/-- Meeting in decimal is exactly membership in a common doubling cycle. -/
theorem decimalCycles (e : Nat) : ExactCycles 10 9 e :=
  Decimal.fromThree (decimalThree e)

/-- The explicit criterion, with independent iteration counts. -/
theorem decimalIff {e x y : Nat} (hx : Permitted e x) (hy : Permitted e y) :
    Meet 10 e x y ↔ Nat.gcd (x+e) 9=Nat.gcd (y+e) 9 :=
  decimalOfExact (decimalCycles e) hx hy

theorem decimalCount (e : Nat) : ExactlyThree 10 e :=
  decimalCountOfCycles (decimalCycles e)

/-- In the ordinary decimal river every positive start meets its gcd with nine. -/
theorem decimalRepresentative (x : Nat) (hx : 0<x) : Meet 10 0 x (Nat.gcd x 9) := by
  have div := Nat.gcd_dvd_right x 9
  have pos : 0<Nat.gcd x 9 := Nat.pos_of_dvd_of_pos div (by decide)
  rw [decimalIff (.inr hx) (.inr pos),Nat.add_zero,Nat.add_zero,Nat.gcd_eq_left div]

end Classification

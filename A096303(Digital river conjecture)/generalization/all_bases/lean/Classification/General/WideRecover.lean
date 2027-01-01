import Classification.General.WideRecoverRun
import Classification.General.WideRecoverPlace
import Classification.General.WideReverse

/-! Unconditional recovery of one lost comparison in DigitWitness §3. -/
namespace Classification.General.WideRecover

theorem recover {b : Nat} {A : Int} (hb : 128 ≤ b) (cost : -(↑(b/4 : Nat):Int) ≤ A)
    (cap : A ≤ b) : Law b A := by
  apply recover_of_estimate hb cost cap
  intro K large lo hi f init span time steps
  exact WideReverse.bound hb cost large init span time steps

end Classification.General.WideRecover

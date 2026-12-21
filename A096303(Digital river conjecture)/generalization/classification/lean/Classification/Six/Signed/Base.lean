import Classification.Six.Signed.Frame
import Classification.Six.Signed.Seed

namespace Classification.Six.Signed

/-- The global reverse ceiling permits a direct start at clock 1296,
    avoiding a second localization inside that word. -/
theorem baseValue {x : Int} (g : Input 1294 0 1 x) :
    run 1294 0 0 (U 1294) x=1349 := by
  have rev : R.Rev 1 (5*4) 593 false :=
    R.revMono ReverseWord.revOne (by decide) (by decide) (Nat.le_refl _)
  obtain ⟨y,b,r⟩ := frame (T:=6^4) (V:=593) (B:=1296) (by decide : 1294≤1294)
    (by decide : 0≤1) (by decide) (by decide +kernel) g
    (fun a p => highPower (by decide : 1294≤6^4+5*4) rev a p)
  have low := b.low 1296 (Nat.le_refl _)
  have high := b.high 1296 (Nat.le_refl _)
  rw [digEq 1296 (by decide),show dig 1296=1 by decide] at low
  rw [r 1296 (Nat.le_refl _)]
  exact seedValue (by omega) (b.stamp 1296 (Nat.le_refl _))

theorem base : Same 1294 0 0 1 :=
  fun _ _ a b => (baseValue a).trans (baseValue b).symm

end Classification.Six.Signed

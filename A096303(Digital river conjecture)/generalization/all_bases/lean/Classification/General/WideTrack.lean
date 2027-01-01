import Classification.General.ExitEval
import Classification.General.Reach

/-! Interface between a two-digit witness and the early-exit proof.
The comparison has price A-1 while its terminal test uses price A. -/
namespace Classification.General.WideTrack

def endDebt (b s : Nat) (y : Int) : Nat :=
  ((s:Int) + ↑(6*b^2 : Nat) - 1 - y + ↑(b^2 : Nat)).toNat

structure Good (b : Nat) (A p : Int) (U : Nat → Int) : Prop where
  lower : ∀ t : Nat, (t:Int) - ↑(9*b^2 : Nat) ≤ U t
  upper : ∀ t : Nat, U t + ↑(22*b : Nat) ≤ (t:Int) + ↑(b^2 : Nat)
  gain : ∀ t : Nat, U (t+1) ≤ U t + ↑(3*b : Nat)
  phase : ∀ t : Nat, Chart.Normal b (A-1) ⟨t,U t⟩ p
  move : ∀ t : Nat, 0 ≤ U t → U (t+1) ≤ Chart.positive b (A-1) t (U t).toNat
  finish : ∀ s, b^2 ∣ s → ExitEval.wins b A 0 (6*b^2) (endDebt b s (U s)) = true

end Classification.General.WideTrack

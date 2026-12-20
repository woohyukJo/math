import Ternary.Initial
import Ternary.Periodic
import Ternary.Terminal

namespace Ternary

theorem terminal_run (v : Int) (hlo : -1094 ≤ v) (hhi : v ≤ 6636) :
    run 2187 0 0 19683 v = run 2187 0 0 6522 2068 := by
  have finite := Base.terminal (v+1094).toNat (by omega) (by simp [Base.has])
  unfold Base.good Base.decode at finite
  rw [show (((v+1094).toNat : Nat) : Int)-1094 = v by omega] at finite
  exact finite

theorem base_aux (u w : Nat) (hu : u = U 2187) (hw : w = W 2187) :
    ∀ y, Within 2187 y → run 2187 0 0 u y = run 2187 0 0 6522 2068 := by

  intro y hy
  let a := u - w
  let z := run 2187 0 a w y
  let n := a - 19683
  have h : u = (19683+n) + w := by
    unfold n a; rw [hu,hw]; unfold U W
    omega
  have ha : 19683+n = a := by
    unfold n a; rw [hu,hw]; unfold U W
    omega
  have hz : -1093 ≤ z ∧ z ≤ 2187 := by
    unfold z a
    rw [hu,hw]
    exact initial 2187 0 (by decide) (by decide) y hy
  have bound := Base.band_spec (19683+n)
  have hrun := Base.propagate 19683 n (by decide)
    (by unfold n a; rw [hu,hw]; unfold U W; omega) z (by omega) (by omega)
  let v := run 2187 0 19683 n z
  have hlo : -1094 ≤ v := hrun.1
  have hhi : v ≤ 6636 := by
    have b := (Base.band_spec 19683).2.1
    unfold v
    omega
  rw [h,splitRun,Nat.zero_add,splitRun,Nat.zero_add]
  rw [ha]
  exact terminal_run v hlo hhi

theorem base : Collapse 2187 0 := ⟨_, base_aux _ _ rfl rfl⟩

end Ternary

import Nonary.Initial
import Nonary.Seeds
import Nonary.Terminal

namespace Nonary

theorem propagate {f : Nat → Nat} (hf : ∀ i, 6561 ≤ f i ∧ f i ≤ 6998 ∧
    ∀ x ≤ f (i+1), F x+0 ≤ f i+s i)
    (a n : Nat) (hn : a+n ≤ 9^399)
    (y : Int) (hl : -3199 ≤ y) (hu : y ≤ f (a+n)) :
    -3199 ≤ run 6399 0 a n y ∧ run 6399 0 a n y ≤ f a := by
  induction n generalizing y with
  | zero => exact ⟨hl,hu⟩
  | succ n ih =>
    rw [← Nat.add_assoc] at hu hn
    rw [run]
    have h := (hf (a+n)).2.2 y.toNat (by omega)
    have b := (hf (a+n)).1
    have c := s_le_of_lt_pow 399 (a+n) hn
    have d := s_le_of_lt_pow 4 (-1-y).toNat (by change _ < 6561; omega)
    apply ih (by omega)
    all_goals unfold update F at *; rw [Nat.add_zero]; split <;> omega

theorem terminal_run (v : Int) (hlo : -3199 ≤ v) (hhi : v ≤ 6998) :
    run 6399 0 0 6561 v = run 6399 0 0 682 6544 := by
  have finite := Base.terminal (v+3199).toNat (by omega) (by simp [Base.has])
  unfold Base.good Base.decode at finite
  rw [show (((v+3199).toNat : Nat) : Int)-3199 = v by omega] at finite
  exact finite

theorem base_aux (u w : Nat) (hu : u = U 6399) (hw : w = W 6399) :
    ∀ y, Within 6399 y → run 6399 0 0 u y = run 6399 0 0 682 6544 := by

  intro y hy
  let a := u - w
  let z := run 6399 0 a w y
  let n := a - 6561
  have h : u = (6561+n) + w := by
    unfold n a; rw [hu,hw]; unfold U W
    omega
  have ha : 6561+n = a := by
    unfold n a; rw [hu,hw]; unfold U W
    omega
  have hz : -3199 ≤ z ∧ z ≤ 6399 := by
    unfold z a
    rw [hu,hw]
    exact initial 6399 0 (by decide) (by decide) y hy
  obtain ⟨f,hf⟩ := rev0
  have bound := hf (6561+n)
  have hrun := propagate hf 6561 n
    (by unfold n a; rw [hu,hw]; unfold U W; omega) z (by omega) (by omega)
  let v := run 6399 0 6561 n z
  have hlo : -3199 ≤ v := hrun.1
  have hhi : v ≤ 6998 := by
    have b := (hf 6561).2.1
    unfold v
    omega
  rw [h,splitRun,Nat.zero_add,splitRun,Nat.zero_add]
  rw [ha]
  exact terminal_run v hlo hhi

theorem base : Collapse 6399 0 := ⟨_, base_aux _ _ rfl rfl⟩

end Nonary

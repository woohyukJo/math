import Quaternary.Initial
import Quaternary.Seeds
import Quaternary.Terminal

namespace Quaternary

theorem propagate {f : Nat → Nat} (hf : ∀ i, 1024 ≤ f i ∧ f i ≤ 1188 ∧
    ∀ x ≤ f (i+1), F x+0 ≤ f i+s i)
    (a n : Nat) (hn : a+n ≤ 4^124)
    (y : Int) (hl : -374 ≤ y) (hu : y ≤ f (a+n)) :
    -374 ≤ run 749 0 a n y ∧ run 749 0 a n y ≤ f a := by
  induction n generalizing y with
  | zero => exact ⟨hl,hu⟩
  | succ n ih =>
    rw [← Nat.add_assoc] at hu hn
    rw [run]
    have h := (hf (a+n)).2.2 y.toNat (by omega)
    have b := (hf (a+n)).1
    have c := s_le_of_lt_pow 124 (a+n) hn
    have d := s_le_of_lt_pow 5 (-1-y).toNat (by change _ < 1024; omega)
    apply ih (by omega)
    all_goals unfold update F at *; rw [Nat.add_zero]; split <;> omega

theorem terminal_run (v : Int) (hlo : -374 ≤ v) (hhi : v ≤ 1188) :
    ∃ j<3, run 749 0 0 16384 v = run 749 0 0 9871 (Base.target j) := by
  have finite := Base.terminal (v+374).toNat (by omega) (by simp [Base.has])
  unfold Base.good Base.decode at finite
  rw [show (((v+374).toNat : Nat) : Int)-374 = v by omega] at finite
  exact finite

theorem base_aux (u w : Nat) (hu : u = U 749) (hw : w = W 749) :
    ∀ y, Within 749 y → ∃ j<3, run 749 0 0 u y = run 749 0 0 9871 (Base.target j) := by

  intro y hy
  let a := u - w
  let z := run 749 0 a w y
  let n := a - 16384
  have h : u = (16384+n) + w := by
    unfold n a; rw [hu,hw]; unfold U W
    omega
  have ha : 16384+n = a := by
    unfold n a; rw [hu,hw]; unfold U W
    omega
  have hz : -374 ≤ z ∧ z ≤ 749 := by
    unfold z a
    rw [hu,hw]
    exact initial 749 0 (by decide) (by decide) y hy
  obtain ⟨f,hf⟩ := rev0
  have bound := hf (16384+n)
  have hrun := propagate hf 16384 n
    (by unfold n a; rw [hu,hw]; unfold U W; omega) z (by omega) (by omega)
  let v := run 749 0 16384 n z
  have hlo : -374 ≤ v := hrun.1
  have hhi : v ≤ 1188 := by
    have b := (hf 16384).2.1
    unfold v
    omega
  rw [h,splitRun,Nat.zero_add,splitRun,Nat.zero_add]
  rw [ha]
  exact terminal_run v hlo hhi

theorem base : Collapse 749 0 := ⟨fun j => run 749 0 0 9871 (Base.target j), base_aux _ _ rfl rfl⟩

end Quaternary

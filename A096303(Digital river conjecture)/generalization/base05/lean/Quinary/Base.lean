import Quinary.Initial
import Quinary.Seeds
import Quinary.Terminal

namespace Quinary

theorem propagate {f : Nat → Nat} (hf : ∀ i, 3125 ≤ f i ∧ f i ≤ 3266 ∧
    ∀ x ≤ f (i+1), F x+0 ≤ f i+s i)
    (a n : Nat) (hn : a+n ≤ 5^374)
    (y : Int) (hl : -1499 ≤ y) (hu : y ≤ f (a+n)) :
    -1499 ≤ run 2999 0 a n y ∧ run 2999 0 a n y ≤ f a := by
  induction n generalizing y with
  | zero => exact ⟨hl,hu⟩
  | succ n ih =>
    rw [← Nat.add_assoc] at hu hn
    rw [run]
    have h := (hf (a+n)).2.2 y.toNat (by omega)
    have b := (hf (a+n)).1
    have c := s_le_of_lt_pow 374 (a+n) hn
    have d := s_le_of_lt_pow 5 (-1-y).toNat (by change _ < 3125; omega)
    apply ih (by omega)
    all_goals unfold update F at *; rw [Nat.add_zero]; split <;> omega

theorem terminal_run (v : Int) (hlo : -1499 ≤ v) (hhi : v ≤ 3266) :
    run 2999 0 0 15625 v = run 2999 0 0 11124 2490 := by
  have finite := Base.terminal (v+1499).toNat (by omega) (by simp [Base.has])
  unfold Base.good Base.decode at finite
  rw [show (((v+1499).toNat : Nat) : Int)-1499 = v by omega] at finite
  exact finite

theorem base_aux (u w : Nat) (hu : u = U 2999) (hw : w = W 2999) :
    ∀ y, Within 2999 y → run 2999 0 0 u y = run 2999 0 0 11124 2490 := by

  intro y hy
  let a := u - w
  let z := run 2999 0 a w y
  let n := a - 15625
  have h : u = (15625+n) + w := by
    unfold n a; rw [hu,hw]; unfold U W
    omega
  have ha : 15625+n = a := by
    unfold n a; rw [hu,hw]; unfold U W
    omega
  have hz : -1499 ≤ z ∧ z ≤ 2999 := by
    unfold z a
    rw [hu,hw]
    exact initial 2999 0 (by decide) (by decide) y hy
  obtain ⟨f,hf⟩ := rev0
  have bound := hf (15625+n)
  have hrun := propagate hf 15625 n
    (by unfold n a; rw [hu,hw]; unfold U W; omega) z (by omega) (by omega)
  let v := run 2999 0 15625 n z
  have hlo : -1499 ≤ v := hrun.1
  have hhi : v ≤ 3266 := by
    have b := (hf 15625).2.1
    unfold v
    omega
  rw [h,splitRun,Nat.zero_add,splitRun,Nat.zero_add]
  rw [ha]
  exact terminal_run v hlo hhi

theorem base : Collapse 2999 0 := ⟨_, base_aux _ _ rfl rfl⟩

end Quinary

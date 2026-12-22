import Quaternary.Stride.Initial
import Quaternary.Stride.Seeds
import Quaternary.Stride.Terminal

namespace Quaternary.Stride

theorem propagate {f : Nat → Nat} (hf : ∀ i, 768 ≤ f i ∧ f i ≤ 1121 ∧
    ∀ x ≤ f (i+1), F x+0 ≤ f i+rho i)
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
    have c := rhoSmall 124 (a+n) hn
    have d := s_le_of_lt_pow 5 (-1-y).toNat (by change _ < 1024; omega)
    apply ih (by omega)
    all_goals unfold update F at *; rw [Nat.add_zero]; split <;> omega

theorem terminal_run (v : Int) (hlo : -374 ≤ v) (hhi : v ≤ 1121) :
    Chi 16384 v → run 749 0 0 16384 v = run 749 0 0 10354 735 := by
  intro h
  change (1-2*(16384:Int)+v)%3=2 at h
  have finite := Base.terminal (v+374).toNat (by omega) (by simp [Base.has];omega)
  unfold Base.good Base.decode at finite
  rw [show (((v+374).toNat : Nat) : Int)-374 = v by omega] at finite
  exact finite

theorem base_aux (u w : Nat) (hu : u = U 749) (hw : w = W 749) :
    ∀ y, Within 749 y → Chi (U 749) y → run 749 0 0 u y = run 749 0 0 10354 735 := by

  intro y hy cy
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
  have hhi : v ≤ 1121 := by
    have b := (hf 16384).2.1
    unfold v
    omega
  rw [h,splitRun,Nat.zero_add,splitRun,Nat.zero_add]
  rw [ha]
  apply terminal_run v hlo hhi
  have cv : Chi (16384+n) z := by
    rw [ha]
    have cy' : Chi (a+w) y := by rw [show a+w=U 749 by omega];exact cy
    exact chiRun (K:=749) (e:=0) (by decide) cy'
  exact chiRun (K:=749) (e:=0) (a:=16384) (n:=n) (by decide) cv

theorem base : Collapse 749 0 := ⟨run 749 0 0 10354 735, base_aux _ _ rfl rfl⟩

end Quaternary.Stride

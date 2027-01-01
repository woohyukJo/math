import Classification.General.PreInsideSigned
import Classification.General.PreInsideCost

/-! Common conditions for the two ranges of inner reset heights, all valid at sufficiently large orders of a fixed radix. -/
namespace Classification.General.PreFast.Sync
open Matched Prices
variable {b g k h n l m i j J V K L d w t lo hi u v M H s q a T W C e B N U Y : Nat}
  {allow : Int → Prop} {p π A : Int} {x y : Nat → Nat} {f f' : Nat → Nat → Nat}

open PreTerminal (Mark)
variable {F : Mark → Prop} {r : Obstruction.Row}

open Physical.Pre.Outer (Cost)

structure Bounds (b h g : Nat) (allow : Int → Prop) : Prop where
  setup : Setup b h g allow
  inner : Setup b (h-1) g allow
  reserve : Cost b (h+1)
  peak : ∃ A K, LinearPeak b A K allow ∧ 25*((g:Int)-A)≤14*(b:Int) ∧
    100*(cost b K*h)≤b^h ∧ cost b K*h≤PreNext.entry h
  keep : PreUnitLift.Retain b 0 40 (h+1)
  protect : PreUnitLift.Retain b 0 4 h
  merge : Merges b (g+1) allow h

theorem bounds (hb : 128≤b) (peak : LinearPeak b A K allow)
    (span : 25*((g:Int)-A)≤14*(b:Int)) (ready : ∃ N, ∀ h≥N, Setup b h g allow)
    (merge : ∃ N, ∀ h≥N, Merges b (g+1) allow h) :
    ∃ N, ∀ h≥N, Bounds b h g allow := by
  obtain ⟨H,p⟩ := ready
  obtain ⟨E,m⟩ := merge
  obtain ⟨T,r⟩ := Physical.Pre.Outer.costs hb
  obtain ⟨W,keep⟩ := PreUnitLift.retention (by omega : 2≤b) 0 (by decide : 0<40)
  obtain ⟨D,stay⟩ := PreUnitLift.retention (by omega : 2≤b) 0 (by decide : 0<4)
  obtain ⟨U,step⟩ := affine_pow (by omega : 2≤b) (100*cost b K) 0
  refine ⟨H+E+T+W+U+D+2*cost b K+10,?_⟩
  intro h l
  have wide := step h (by omega)
  rw [Nat.mul_assoc] at wide
  have cap := Nat.mul_le_mul (by omega : 2*cost b K≤h+1) (show h≤h+1 by omega)
  rw [Nat.mul_assoc] at cap
  exact ⟨p h (by omega),p _ (by omega),r _ (by omega),
    ⟨A,K,peak,span,by omega,by unfold PreNext.entry;omega⟩,keep _ (by omega),stay _ (by omega),m h (by omega)⟩

theorem Six.numbers (z : Six b h d g L allow f) (a' : InnerDigit b d j m J) :
    4≤d ∧ d+5<b ∧ J<b ∧ 14*b/25+J+3<b ∧
    b^h+(b-d)*b^h+1<b^(h+1) ∧ 2≤m := by
  have := z.setup.base
  have := a'.min
  have := a'.top
  have := a'.small
  have := a'.time.finish.2.2.1
  have := z.setup.long
  have := pow_grows (by omega : 2≤b) h
  have le := Nat.mul_le_mul_right (b^h) (by omega : b-d+2≤b)
  rw [Nat.add_mul,← Nat.pow_succ',Nat.succ_eq_add_one] at le
  omega

end Classification.General.PreFast.Sync

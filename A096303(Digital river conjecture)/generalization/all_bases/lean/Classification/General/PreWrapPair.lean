import Classification.General.PreWrapSingle
import Classification.General.PreWrapReset

/-! If the last reset is not late, both of the first two words have one hit each. Their half-open timing intervals have length one clock cell. -/
namespace Classification.General.PreFast.Sync
open Matched
open Physical.Pre.Outer (Cost)
variable {b g k h n l m i j J V K L d w t lo hi u v R M H s q a T W C e B N U P Y X Z I J' Y' F G : Nat}
  {allow : Int → Prop} {p π A : Int} {x y : Nat → Nat} {f : Nat → Nat → Nat}

structure OuterDigit (b d j m e : Nat) : Prop where
  min : 3≤d
  top : d<b/4
  time : Timing b d (d+3) j m
  endTime : Limit b d d (delay b d) m
  window : Grid.Valid b (d+2) 0 (d+2) (b-d-(d+2)-e) (b-d) false

namespace Series
variable (z : Series b h d g L allow π f) (r : Setup b h g allow)
    (test : OuterDigit b d j m e)
include z r

theorem small : 20*(L+8*b*h)≤b^(h+1) := by
  have := z.upper
  have hb := z.base
  have huge := Nat.mul_le_mul_right (b^h) hb
  have space := r.room
  rw [Nat.mul_assoc 100] at space
  rw [Nat.pow_succ',Nat.mul_assoc 8];omega

include test

theorem frame (hq : q≤3) : Frame b h d g (d+q) L allow (f q) := by
  have := test.min
  have := test.top
  have := z.base
  exact ⟨r,test.min,by omega,z.cap,by omega,by omega,by have := z.small r;omega,
    z.word q hq,fun i l => (z.size q hq i l).2⟩

theorem decisive (init : GoodInput b h d (d+1) (f 1 0)) :
    ∃ s, Late b h d (f 0) s := by
  have := test.min
  have := z.cap
  have next := (z.frame r test (by decide : 1≤3)).propagate (by omega) test.time (by omega) init
  rw [← z.next 0 (by decide),Nat.add_zero,Nat.add_sub_cancel] at next
  obtain ⟨t,l,u,hit,last⟩ := (z.frame r test (by decide : 0≤3)).terminal
    (Nat.le_refl d) test.endTime (by omega) (Nat.le_refl d) next
  rw [← Nat.add_mul,show d+0-1+(b-d)=b-1 by omega] at u
  exact ⟨t,Nat.le_of_lt l,u,hit,last⟩

theorem pair (fail : ¬∃ s, Late b h d (f 0) s) :
    (∃ t, Single b h d (d+3) (f 3) t) ∧ (∃ t, Single b h d (d+2) (f 2) t) := by
  have := test.min
  have no1 := fun init => fail (z.decisive r test init)
  have no2 : ¬GoodInput b h d (d+2) (f 2 0) := by
    intro init
    have step := ((z.frame r test (by decide : 2≤3)).propagate
      (by omega) test.time (by omega) init).good test.time.low
    rw [← z.next 1 (by decide),show d+2-1=d+1 by omega] at step
    exact no1 step
  constructor
  · apply (z.frame r test (by decide : 3≤3)).single (Nat.le_refl _) test.time (z.small r)
    rw [← z.next 2 (by decide),show d+3-1=d+2 by omega]
    exact no2
  apply (z.frame r test (by decide : 2≤3)).single (by omega) test.time (z.small r)
  rw [← z.next 1 (by decide),show d+2-1=d+1 by omega]
  exact no1

theorem narrow (c : Single b h d (d+2) (f 2) t) :
    (b-d-(d+2)-e)*b^(h+1)<f 2 0 ∧ f 2 0<(b-d-(d+1))*b^(h+1) := by
  have w := z.frame r test (by decide : 2≤3)
  constructor
  · apply Nat.lt_of_not_ge
    intro small
    have := w.late_start (Nat.le_refl _) test.window small c.cross
    have := c.high
    omega
  apply Nat.lt_of_not_ge
  intro high
  have hit : High b h d (d+2) (f 2 0) := by
    unfold High;rw [show d+2-1=d+1 by omega];exact high
  have early := w.high (by omega) hit c.cross
  have := c.low
  omega
end Series

end Classification.General.PreFast.Sync

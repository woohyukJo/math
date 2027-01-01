import Classification.General.PreInsideExcess

/-! Six words at the inner scale. A bad input at index three requires exactly one hit in each of the words of index five and four. -/
namespace Classification.General.PreFast.Sync
open Matched Prices
variable {b g k h n l m i j J V K L d w t lo hi u v M H s q a T W C e B N U Y : Nat}
  {allow : Int → Prop} {p π A : Int} {x y : Nat → Nat} {f f' : Nat → Nat → Nat}

structure Six (b h d g L : Nat) (allow : Int → Prop) (f : Nat → Nat → Nat) : Prop where
  setup : Setup b h g allow
  reset : L+8*b*h≤b^(h+1)
  word : ∀ q≤5, Word b h d g q L allow (f q)
  size : ∀ q≤5, ∀ i≤b^(h+1), f q i≤pivot b h d+bill b h
  join : ∀ q<5, f q 0=f (q+1) (b^(h+1))

structure Only (b h d q : Nat) (x : Nat → Nat) (t : Nat) : Prop where
  cross : Cross b h d x 0 t
  last : Last b h d x t
  left : (q-1)*b^h≤t
  right : t<(q+1)*b^h

namespace Six
variable (z : Six b h d g L allow f) (a' : InnerDigit b d j m J)
include z a'

theorem frame (low : 1≤q) (top : q≤5) :
    Frame b h d g q L allow (f q) := by
  have := z.setup.base
  have := a'.top
  exact ⟨z.setup,by have := a'.min;omega,a'.range,by omega,low,by omega,z.reset,
    z.word q top,z.size q top⟩

theorem only (min : 2≤q) (max : q≤5) (bad : ¬GoodInput b h d (q-1) (f (q-1) 0)) :
    ∃ t, Only b h d q (f q) t := by
  have r := z.frame a' (by omega) max
  obtain ⟨t,c,u⟩ := r.first
  rw [z.join (q-1) (by omega : q-1<5),Nat.sub_add_cancel (by omega : 1≤q)] at bad
  have alone : Last b h d (f q) t := Classical.byContradiction
    (fun no => bad ((r.double max a'.time c.atLevel no).good a'.time.low))
  exact ⟨t,c,alone,Nat.le_of_not_gt (fun early => bad (.inl (r.early_high early alone))),
    Nat.lt_of_not_ge (fun late => bad
      (r.split_after late c.atLevel (by have := r.power;omega) alone))⟩

theorem pair (bad : ¬GoodInput b h d 3 (f 3 0)) :
    (∃ t, Only b h d 5 (f 5) t) ∧ (∃ s, Only b h d 4 (f 4) s) := by
  have no : ¬GoodInput b h d 4 (f 4 0) := by
    intro first
    rw [z.join 3 (by decide)] at bad
    exact bad (((z.frame a' (by decide : 1≤4) (by decide)).propagate
      (by decide) a'.time (by decide) first).good a'.time.low)
  exact ⟨z.only a' (q:=5) (by decide) (by decide) no,
    z.only a' (q:=4) (by decide) (by decide) bad⟩

theorem narrow (c : Only b h d 4 (f 4) t) :
    (b-d-6)*b^(h+1)<f 4 0 ∧ f 4 0<(b-d-3)*b^(h+1) := by
  have r := z.frame a' (by decide : 1≤4) (by decide)
  have l : 3*b^h≤t := c.left
  have u : t<5*b^h := c.right
  constructor
  · apply Nat.lt_of_not_ge
    intro small
    have := r.late_start (Nat.le_refl _) a'.window small c.cross
    omega
  apply Nat.lt_of_not_ge
  intro high
  have early := r.high (by decide) high c.cross
  exact Nat.not_lt.mpr l early

theorem last (ok : GoodInput b h d 3 (f 3 0)) :
    ∃ t, (14*b/25+J+3)*b^h<t ∧ t≤b^h+(b-d)*b^h+1 ∧
      pivot b h d≤f 2 t ∧ Last b h d (f 2) t := by
  have high := (z.frame a' (by decide : 1≤3) (by decide)).propagate
    (by decide) a'.time (by decide) ok
  rw [← z.join 2 (by decide)] at high
  have := a'.min
  simpa only [show 2-1=1 by decide,Nat.one_mul] using
    (z.frame a' (by decide : 1≤2) (by decide)).terminal (Nat.le_refl _) a'.endTime
      (by decide) (by omega) high
end Six

end Classification.General.PreFast.Sync

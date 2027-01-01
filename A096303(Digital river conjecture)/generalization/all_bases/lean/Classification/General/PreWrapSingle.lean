import Classification.General.PreWrapCarry

/-! The only escape from propagation by high and moderate inputs is a unique hit in a narrow clock interval. -/
namespace Classification.General.PreFast.Sync
open Matched
open Physical.Pre.Outer (Cost)
variable {b g k h n l m i j J V K L d w t lo hi u v R M H s q a T W C e B N U P Y X Z I J' Y' F G : Nat}
  {allow : Int → Prop} {p π A : Int} {x y : Nat → Nat} {f : Nat → Nat → Nat}

def GoodInput (b h d q v : Nat) :=
  High b h d q v ∨ v≤moderate b*b^(h+1)

structure Single (b h d q : Nat) (x : Nat → Nat) (t : Nat) : Prop where
  cross : Cross b h d x 0 t
  last : Last b h d x t
  low : (q-1)*b^h≤t
  high : t<q*b^h

theorem HighOr.good (h' : HighOr b h d q m v) (small : m≤moderate b) :
    GoodInput b h d q v := by
  rcases h' with a|a
  · exact .inl a
  exact .inr (Nat.le_trans (Nat.le_of_lt a) (Nat.mul_le_mul_right _ small))

namespace Frame
variable (r : Frame b h d g q L allow x)
include r

theorem double (fee : q≤a) (law : Timing b d a j m)
    (hit : pivot b h d≤x t) (two : ¬Last b h d x t) :
    HighOr b h d (q-1) m (x (b^(h+1))) := by
  obtain ⟨s,c⟩ := another two
  by_cases done : s=b^(h+1)
  · have high := c.atLevel
    rw [done] at high
    exact .inl (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) high)
  exact .inr (r.second fee law hit c (by have := c.right;omega))

theorem propagate (fee : q≤a) (law : Timing b d a j m) (price : 2≤q)
    (init : GoodInput b h d q (x 0)) :
    HighOr b h d (q-1) m (x (b^(h+1))) := by
  rcases init with large|small
  · obtain ⟨t,c,_⟩ := r.first
    by_cases last : Last b h d x t
    · exact .inl (r.early_high (r.high price large c) last)
    exact r.double fee law c.atLevel last
  exact .inr (r.moderate_end fee law small)

theorem single (fee : q≤a) (law : Timing b d a j m)
    (small : 20*(L+8*b*h)≤b^(h+1))
    (avoid : ¬GoodInput b h d (q-1) (x (b^(h+1)))) :
    ∃ t, Single b h d q x t := by
  obtain ⟨t,c,bound⟩ := r.first
  have last : Last b h d x t := Classical.byContradiction (fun two =>
    avoid ((r.double fee law c.atLevel two).good law.low))
  refine ⟨t,c,last,Nat.le_of_not_gt (fun early =>
    avoid (.inl (r.early_high early last))),?_⟩
  exact Nat.lt_of_not_ge (fun late => avoid
    (r.late_split small late c.atLevel (by have := r.power;omega) last))

theorem terminal (fee : q≤a) (law : Limit b d a j m)
    (price : 2≤q) (small : q≤d) (init : HighOr b h d q m (x 0)) :
    ∃ t, j*b^h<t ∧ t≤(q-1)*b^h+(b-d)*b^h+1 ∧ pivot b h d≤x t ∧ Last b h d x t := by
  obtain ⟨t,c,bound⟩ := r.first
  rcases init with high|low
  · obtain ⟨i,u,next⟩ := r.force (r.high price high c) small
    have late : j*b^h<i := by have := r.separated fee law.separate c.atLevel next;omega
    exact ⟨i,late,u,next.atLevel,r.final fee law.separate law.long late next.atLevel⟩
  have later := r.late_start fee law.start (Nat.le_of_lt low) c
  exact ⟨t,later,by omega,c.atLevel,r.final fee law.separate law.long later c.atLevel⟩
end Frame

end Classification.General.PreFast.Sync

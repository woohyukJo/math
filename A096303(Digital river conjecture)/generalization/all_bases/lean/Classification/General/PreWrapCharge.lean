import Classification.General.PreWrapResponse

/-! At a fixed terminal mark and remaining duration at most one outer digit fails. The phase of the mark advances by the remaining duration and three more words. -/
namespace Classification.General.PreFast.Sync
open Matched
open Physical.Pre.Outer (Cost)
variable {b g k h n l m i j J V K L d w t lo hi u v R M H s q a T W C e B N U P Y X Z I J' Y' F G : Nat}
  {allow : Int → Prop} {p π A : Int} {x y : Nat → Nat} {f : Nat → Nat → Nat}

open PreTerminal (Mark Seen)
variable {c : Mark}

open PreTag (stamp roll)

structure Charge (b h g d t : Nat) (c : Mark) (π : Int) : Prop where
  length : t≤steps b d
  phase : roll b (3*b^(h+1)+t*b^h) (stamp b (g+1:Nat) c)=π%↑(b-1)
  entry : ∃ v, Response b h g t c v ∧
    NextHit b h g d ((steps b d-t-1)*b^(h+1)+v)

theorem Witness.small (z : Witness b h g d e allow π p lo x)
    (hd : 3≤d) (fit : d<b/4) :
    x (steps b d*b^h)+b^(h+1)<steps b d*b^(h+1) := by
  have le := Nat.mul_le_mul_right (b^(h+1)) (by unfold steps;omega :
    b-d-(d+1)+1≤steps b d)
  rw [Nat.succ_mul] at le
  have := z.high
  omega

theorem Witness.charge (z : Witness b h g d e allow π p lo x)
    (hb : 128≤b) (hd : 3≤d) (fit : d<b/4) (keep : PreUnitLift.Retain b 0 4 (h+1))
    (pos : 1≤i) (le : i≤steps b d)
    (seen : Located b h i lo (steps b d*b^h) x c) :
    Charge b h g d (steps b d-i) c π := by
  obtain ⟨v,response,endpt⟩ := z.pass.outcome hb keep pos le
    (Nat.sub_le _ _) (z.small hd fit) seen
  obtain ⟨_,_,t,l,u,time,val⟩ := seen
  have atCut := PreTag.atCut (by omega : 2≤b) time (v:=x t)
    (by rw [Nat.mul_left_comm b i,← Nat.pow_succ'];exact val) (z.pass.phase t l u)
  refine ⟨Nat.sub_le _ _,?_,v,response,?_⟩
  · rw [atCut,PreTag.roll_add,Nat.add_assoc,← Nat.add_mul,Nat.sub_add_cancel le]
    exact z.endTag
  rw [Nat.sub_sub_self le,← endpt]
  exact z.next

theorem Charge.unique (hb : 2≤b)
    (small : i+3+t≤b) (short : j+3+t≤b)
    (one : Charge b h g i t c π) (two : Charge b h g j t c π) : i=j := by
  obtain ⟨v,l,hit⟩ := one.entry
  obtain ⟨w,r',hit'⟩ := two.entry
  have eq := l.unique r'
  apply NextHit.unique hb (by omega) (by omega) hit hit'
  rw [eq,Nat.add_right_comm _ w,Nat.add_right_comm ((steps b j-t-1)*b^(h+1)) w,
    ← Nat.add_mul,← Nat.add_mul]
  rw [show steps b i-t-1+i=steps b j-t-1+j by unfold steps;omega]

end Classification.General.PreFast.Sync

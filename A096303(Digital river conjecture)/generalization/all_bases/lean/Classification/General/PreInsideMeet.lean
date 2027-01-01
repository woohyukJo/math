import Classification.General.PreInsideReturn

/-! Two successful inputs at index three give a meeting, in word one for the lower interval and in word zero for the upper interval. -/
namespace Classification.General.PreFast.Sync
open Matched Prices
variable {b g k h n l m i j J V K L d w t lo hi u v M H s q a T W C e B N U Y : Nat}
  {allow : Int → Prop} {p π A : Int} {x y : Nat → Nat} {f f' : Nat → Nat → Nat}

open PreTerminal (Mark)
variable {F : Mark → Prop} {r : Obstruction.Row}

theorem Six.signed_start (z : Six b h d g L allow f)
    (a' : InnerDigit b d j m J) (ready : Bounds b h g allow) (high : (b-d+3)*b^h≤L)
    (good : GoodInput b h d 3 (f 3 0)) : AtTop b h (f 0) := by
  obtain ⟨t,_,time,hit,last,small⟩ := z.second a' ready good
  obtain ⟨i,l,r,large⟩ := z.return_level a' ready high hit time last
  have path := (z.word 1 (by decide)).ordinary (lo:=i) (Nat.le_refl _)
    (fun j a u => last j (by omega) (by omega))
  have floor := Physical.Pre.Outer.retain z.setup.base (by omega) r (Nat.le_refl _) path
    (Nat.le_refl _) (Nat.le_trans large (Nat.le_add_right _ _)) ready.reserve.tight
  have hb := z.setup.base
  have pay := Nat.le_mul_of_pos_left (h+1) (show 0<b-1 by omega)
  unfold AtTop value
  rw [z.join 0 (by decide),show 0+1=1 by rfl]
  omega

theorem meet (a' : InnerDigit r.b d j m J) (ready : Bounds r.b h g (Group r i))
    (pos : Prices.position r.b h d J L)
    (left : Six r.b h d g L (Group r i) f) (right : Six r.b h d g L (Group r i) f')
    (same : Aligned r.b h g (Group r i) f f')
    (tab : PreNext.Table r i (g+1) T W N F) (large : N≤h)
    (one : GoodInput r.b h d 3 (f 3 0)) (two : GoodInput r.b h d 3 (f' 3 0)) :
    Meet r.b h f f' := by
  have := left.setup.base
  have := a'.top
  rcases pos with low|high
  · exact same.small (by omega) left right ready.merge
      (left.ordinary a' ready low.2 one) (right.ordinary a' ready low.2 two)
  exact same.high (by omega) left right tab large
    (left.signed_start a' ready high.1 one) (right.signed_start a' ready high.1 two)

end Classification.General.PreFast.Sync

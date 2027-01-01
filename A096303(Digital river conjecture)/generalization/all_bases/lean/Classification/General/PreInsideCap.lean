import Classification.General.PreInsideBounds

/-! An excess over the selected spatial digit is subcritical. The high range uses the full modulus as pivot, whose digit sum is one. -/
namespace Classification.General.PreFast.Sync
open Matched Prices
variable {b g k h n l m i j J V K L d w t lo hi u v M H s q a T W C e B N U Y : Nat}
  {allow : Int → Prop} {p π A : Int} {x y : Nat → Nat} {f f' : Nat → Nat → Nat}

open PreTerminal (Mark)
variable {F : Mark → Prop} {r : Obstruction.Row}

namespace Six
variable (z : Six b h d g L allow f) (a' : InnerDigit b d j m J)
    (ready : Bounds b h g allow)
include z a' ready

theorem cap (price : 1≤q) (high : q≤2) (early : (14*b/25+J+3)*b^h<t)
    (fit : t<b^(h+1)) (hit : pivot b h d≤f q t) (final : Last b h d (f q) t)
    (digit : v≤b) (start : L≤v*b^h) (mass : digits b v≤J) :
    f q (b^(h+1)) ≤ v*b^h+b^h/100 ∧
    f q (b^(h+1)) ≤ v*b^h+PreNext.entry h := by
  have num := z.numbers a'
  have hb := z.setup.base
  have := z.setup.hi
  have := z.setup.long
  have := pow_grows (by omega : 2≤b) h
  obtain ⟨A,K,peak,span,small,limit⟩ := ready.peak
  have frame := z.frame a' price (by omega)
  have path := frame.word.ordinary (lo:=t+1) (Nat.le_refl _)
    (fun i l u => final i l (Nat.le_of_lt u))
  have init := (frame.reset hit fit).1
  obtain ⟨p,ok,ph⟩ := frame.word.phase
  have bound := pivot_peak digit hb (by omega) z.setup.rot peak
    (by omega : 14*b/25+J+3<b)
    (by omega : (↑(g+q:Nat):Int)+↑(digits b v)-↑(14*b/25+J+3:Nat)≤A-1)
    (by omega) (by omega : (14*b/25+J+3)*b^h≤t+1) (Nat.le_refl _) fit (by omega)
    (by omega : f q (t+1)≤v*b^h+8*b*h) path ok
    (ph.restrict (Nat.zero_le _) (Nat.le_refl _))
  omega

theorem ordinary (low : L≤J*b^h) (good : GoodInput b h d 3 (f 3 0)) :
    Small b h (f 1) := by
  obtain ⟨t,late,le,hit,final⟩ := z.last a' good
  have := z.numbers a'
  have := z.setup.base
  have bound := (z.cap a' ready (by decide : 1≤2) (by decide) late
    (by omega) hit final (by omega : J≤b) low
    (by rw [digits_small (by omega) J (by omega)];omega)).1
  have limit := Nat.mul_le_mul_right (b^h) a'.small
  rw [Nat.mul_assoc 100,Nat.mul_assoc 29,← Nat.pow_succ',Nat.succ_eq_add_one] at limit
  rw [Small,z.join 1 (by decide),show 1+1=2 by rfl]
  have := Nat.le_mul_of_pos_left (b^h) (by omega : 0<b)
  rw [← Nat.pow_succ',Nat.succ_eq_add_one] at this
  omega

theorem second (good : GoodInput b h d 3 (f 3 0)) :
    ∃ t, (14*b/25+J+3)*b^h<t ∧ t≤(b-d)*b^h+1 ∧
      pivot b h d≤f 1 t ∧ Last b h d (f 1) t ∧
      f 1 (b^(h+1))≤b^(h+1)+PreNext.entry h := by
  have := z.numbers a'
  have hb := z.setup.base
  have pos := a'.pos
  have eq : digits b b=1 := by simpa using WidePrice.digit_one (by omega : 2≤b) 1
  have low : L≤b*b^h := by
    have := z.reset
    rw [← Nat.pow_succ',Nat.succ_eq_add_one];omega
  obtain ⟨s,early,fit,seen,endAt⟩ := z.last a' good
  have small := (z.cap a' ready (by decide : 1≤2) (by decide) early (by omega) seen endAt
    (Nat.le_refl b) low (by omega)).1
  rw [← z.join 1 (by decide),← Nat.pow_succ',Nat.succ_eq_add_one] at small
  have cap := Nat.mul_le_mul_right (b^(h+1)) (by omega : 2≤m)
  have := Nat.le_mul_of_pos_left (b^h) (by omega : 0<b)
  rw [← Nat.pow_succ',Nat.succ_eq_add_one] at this
  have frame := z.frame a' (Nat.le_refl 1) (by decide)
  obtain ⟨t,c,le⟩ := frame.first
  have large := frame.late_start (by decide) a'.endTime.start (by omega) c
  have final := frame.final (by decide) a'.endTime.separate a'.endTime.long large c.atLevel
  have bound := (z.cap a' ready (Nat.le_refl 1) (by decide) large (by omega)
    c.atLevel final (Nat.le_refl b) low (by omega)).2
  rw [← Nat.pow_succ',Nat.succ_eq_add_one] at bound
  exact ⟨t,large,le,c.atLevel,final,bound⟩
end Six

end Classification.General.PreFast.Sync

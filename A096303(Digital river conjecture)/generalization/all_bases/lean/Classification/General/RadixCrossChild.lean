import Classification.General.RadixCrossTrip

/-! Successive levels reached in a common leading clock cell give an actual child hit. The clock bound is the difference of the second digits, with the upper endpoint open. -/
namespace Classification.General.Radix
namespace Crossing
open Matched

variable {b k h j i m n t r u z w y F K H E L M R Q U W V N a d s p q l lo hi : Nat}
  {D A π : Int} {allow : Int → Prop} {x : Nat → Nat}

namespace Slice
variable {tr : Trip b (k+1) W M E A allow}
variable (e : Slice tr D K i)

def code := tick b k e.t

theorem early (hb : 2≤b) : e.code/b≤M :=
  Nat.le_of_lt_succ (large_digit hb (Nat.lt_trans e.lt (Nat.lt_of_le_of_lt e.hi tr.time)))

theorem bound (hb : 2≤b) : e.code<b*b :=
  clock_width hb (Nat.lt_of_lt_of_le e.lt e.seg.top)

theorem before (f : Slice tr D K (i+1)) : e.r≤f.t := by
  apply Nat.le_of_not_gt;intro old
  exact Nat.not_lt.mpr (f.seg.above f.t (Nat.le_refl _) (Nat.le_of_lt f.lt))
    (e.prior f.t f.lo old)

theorem order (hb : 2≤b) (f : Slice tr D K (i+1)) : e.code≤f.code :=
  time_order hb (Nat.le_trans (Nat.le_of_lt e.lt) (e.before f))

theorem child (hb : 2≤b) (rot : Rotates (b^k) allow)
    (small : i<b) (f : Slice tr D K (i+1)) (same : e.code/b=f.code/b) :
    Nonempty (Trip b k 0 (f.code%b-e.code%b) (nextBudget b K E A)
      (cellPrice b i e.code A) allow) := by
  let T := e.code*b^k
  let Y := i*b^(k+1)
  have st : T≤e.t := (times hb _ _).1
  have right : e.r<(f.code+1)*b^k :=
    Nat.lt_of_le_of_lt (e.before f) (times hb _ _).2
  have low : T≤e.r := Nat.le_trans st (Nat.le_of_lt e.lt)
  obtain ⟨le,short⟩ := width_of_pair hb (e.order hb f) same low right
  have limit : e.r≤(e.code/b+1)*b^(k+1) := by
    rw [same]
    exact Nat.le_trans (Nat.le_of_lt right) (boundary hb _ _)
  obtain ⟨path,tag⟩ := e.seg.cut hb small (Nat.le_refl _) (Nat.le_of_lt e.lt)
    (Nat.le_refl _) st limit (e.bound hb)
  let y := drop T Y tr.x
  have win : b^(k+1)≤y (e.r-T) := by
    have := e.seg.hit
    rw [Nat.succ_mul] at this
    unfold y Y;rw [drop_eval _ _ low];omega
  have under (u : Nat) (left : e.t-T≤u) (hi : u<e.r-T) : y u<b^(k+1) := by
    have := e.seg.before (T+u) (by omega) (by omega)
    rw [Nat.succ_mul] at this
    unfold y Y drop;omega
  refine ⟨e.t-T,e.r-T,y,(2:Int)^T*tr.p,b^(k+1)-(e.r-T),y (e.r-T)-b^(k+1),
    ⟨by have := e.lt;omega,path,under,Nat.add_sub_of_le short,(Nat.add_sub_of_le win).symm⟩,
    rot T (Nat.dvd_mul_left _ _) _ tr.ok,tag,?_,le⟩
  rw [Nat.zero_mul,Nat.zero_add]
  unfold y;rw [drop_eval _ _ st]
  exact e.entry
end Slice
end Crossing

end Classification.General.Radix

import Classification.General.RadixTimingReduction
import Classification.General.PreFloorStage

/-! A two-digit clock prefix is additive up to the end of its leading cell. Subtracting it and one position digit preserves the exact dynamics at the adjusted price. -/
namespace Classification.General.Radix
namespace Crossing
open Matched

variable {b k h j i m n t r u z w y F K H E L M R Q U W V N a d s p q l lo hi : Nat}
  {D A π : Int} {allow : Int → Prop} {x : Nat → Nat}

def offset (b k u z : Nat) := u*b^(k+1)+z*b^k

theorem offset_eq (b k u z : Nat) : offset b k u z=(u*b+z)*b^k := by
  rw [offset,Nat.pow_succ',Nat.add_mul,Nat.mul_assoc]

theorem cost (hb : 2≤b) (hu : u<b) (hz : z<b) (k : Nat) :
    digits b (offset b k u z)=u+z := by
  rw [offset_eq,digits_shift hb]
  have le : z<b^1 := by rwa [Nat.pow_one]
  simpa only [Nat.pow_one,digits_small hb u hu,digits_small hb z hz] using
    digits_prefix hb u 1 z le

theorem split (hb : 2≤b) (hz : z<b)
    (low : offset b k u z≤t) (high : t<(u+1)*b^(k+1)) :
    digits b t=digits b (offset b k u z)+digits b (t-offset b k u z) := by
  have size := Nat.mul_lt_mul_of_pos_right hz (Nat.pow_pos (by omega : 0<b) (n:=k))
  rw [← Nat.pow_succ',Nat.succ_eq_add_one] at size
  rw [Nat.succ_mul] at high
  unfold offset at low ⊢
  have second := PreFloor.clock_split (h:=k+1) hb (by omega) hz
    (by rw [Nat.add_sub_cancel];omega : z*b^(k+1-1)≤t-u*b^(k+1)) (by omega)
  rw [Nat.add_sub_cancel,← Nat.sub_add_eq] at second
  have first := digits_prefix hb u (k+1) (t-u*b^(k+1)) (by omega)
  rw [Nat.add_sub_of_le (by omega)] at first
  rw [first,second,digits_prefix hb u (k+1) (z*b^k) size,digits_shift hb,Nat.add_assoc]

structure Stretch (b k i : Nat) (A π : Int) (x : Nat → Nat) (lo hi : Nat) : Prop where
  order : lo≤hi
  top : hi≤b^(k+2)
  run : ExactPortion b A lo hi x
  phase : PortionPhase b A lo hi x π
  above : ∀ t, lo≤t → t≤hi → i*b^(k+1)≤x t
  before : ∀ t, lo≤t → t<hi → x t<(i+1)*b^(k+1)
  hit : (i+1)*b^(k+1)≤x hi

theorem Stretch.translated (seg : Stretch b k i A π x lo hi)
    (hb : 2≤b) (small : i<b) (hu : u<b) (hz : z<b)
    (left : lo≤l) (ord : l≤r) (right : r≤hi)
    (start : offset b k u z≤l) (stop : r≤(u+1)*b^(k+1)) :
    let T := offset b k u z
    let Y := i*b^(k+1)
    let a := A+i-↑(u+z:Nat)
    ExactPortion b a (l-T) (r-T) (drop T Y x) ∧
      PortionPhase b a (l-T) (r-T) (drop T Y x) ((2:Int)^T*π) := by
  have above := fun j (lj : l≤j) (jr : j≤r) => seg.above j (by omega) (by omega)
  have res := WidePrice.strip hb (seg.run.restrict left right) (seg.phase.restrict left right)
    start (Nat.le_trans start ord) above
    (fun t low high => split hb hz (Nat.le_trans start low) (by omega))
    (fun t low high => by
      have before := seg.before t (by omega) (by omega)
      rw [Nat.succ_mul] at before
      have live := above t low (by omega)
      have eq := digits_prefix hb i (k+1) (x t-i*b^(k+1)) (by omega)
      rwa [Nat.add_sub_of_le live,← digits_shift hb i (k+1)] at eq)
  rw [coefficient,cost hb hu hz,digits_shift hb,digits_small hb i small] at res
  exact res
end Crossing

end Classification.General.Radix

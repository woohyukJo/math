import Classification.General.PreWrapLower

/-! A hit in the last word resets the height close to the shorter power. The pivot itself is a hit. -/
namespace Classification.General.PreFast.Sync
open Matched
open Physical.Pre.Outer (Cost)
variable {b g k h n l m i j J V K L d w t lo hi u v R M H s q a T W C e B N U P Y X : Nat}
  {allow : Int → Prop} {p π A : Int} {x y : Nat → Nat} {f : Nat → Nat → Nat}

def edge (b h : Nat) := (b-1)*b^h
def cost (b K : Nat) := (K+1)*(10*b)
def delay (b d : Nat) := 14*b/25+d+2

structure Late (b h d : Nat) (x : Nat → Nat) (s : Nat) : Prop where
  after : delay b d*b^h≤s
  before : s≤edge b h+1
  hit : pivot b h d≤x s
  last : ∀ i, s<i → i≤b^(h+1) → x i<pivot b h d

theorem edge_eq (hb : 2≤b) (h : Nat) : edge b h+b^h=b^(h+1) := by
  rw [edge,← Nat.succ_mul,show (b-1).succ=b by omega,Nat.pow_succ']

namespace Series
variable (z : Series b h d g L allow π f)
include z

theorem width : 2≤b^h ∧ 2≤b^(h-1) := by
  have := pow_grows (by have := z.base;omega : 2≤b) h
  have := pow_grows (by have := z.base;omega : 2≤b) (h-1)
  have := z.long
  omega

theorem final_word : Word b h d g d L allow (f 0) := z.word 0 (by decide)

theorem reset (late : Late b h d (f 0) s) :
    s+1 ≤ b^(h+1) ∧ L ≤ f 0 (s+1)+(b-1)*(h+1) ∧
    f 0 (s+1)≤b^h+8*b*h ∧
    ExactPortion b (g+d:Nat) (s+1) (b^(h+1)) (f 0) := by
  have hb := z.base
  have := z.width
  have := z.long
  have := z.price
  have := z.cap
  have := z.upper
  have := edge_eq (by omega : 2≤b) h
  have := late.before
  have short : s<b^(h+1) := by omega
  have bound := (z.size 0 (by decide) s (by omega)).2
  have val := z.final_word.step s short
  rw [update,if_neg (Nat.not_lt.mpr late.hit),Chart.positive] at val
  have := late.hit
  have := digits_le_value (by omega : 2≤b) (f 0 s-pivot b h d)
  have := digits_power_bound (by omega : 2≤b) short
  have := Nat.mul_le_mul_right (h+1) (Nat.sub_le b 1)
  rw [Nat.mul_succ b h] at this
  have := Nat.mul_le_mul_left b (by omega : 2≤h)
  rw [Nat.mul_two] at this
  rw [Nat.mul_assoc 8]
  unfold bill at bound
  exact ⟨short,by omega,by omega,z.final_word.ordinary (Nat.le_refl _)
    (fun i l r => late.last i l (Nat.le_of_lt r))⟩

theorem gap : 4*(b^h-L)≤b^(h-1) := by
  have := z.base
  have := z.long
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0<b)
  rw [Nat.mul_left_comm b 4,← Nat.pow_succ',show (h-1).succ=h by omega,
    ← Nat.mul_assoc 4]
  exact z.lower
end Series

end Classification.General.PreFast.Sync

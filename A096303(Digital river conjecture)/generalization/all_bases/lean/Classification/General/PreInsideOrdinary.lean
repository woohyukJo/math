import Classification.General.PreInsideSeries

/-! When the second word has a low output, ordinary merging in the next word occurs before the reset pivot can be hit. -/
namespace Classification.General.PreFast.Sync
open Matched Prices
variable {b g k h n l m i j J V K L d w t lo hi u v M H s q a T W C e B N U Y : Nat}
  {allow : Int → Prop} {p π A : Int} {x y : Nat → Nat} {f f' : Nat → Nat → Nat}

open PreTerminal (Mark)
variable {F : Mark → Prop} {r : Obstruction.Row}

def Aligned (b h g : Nat) (allow : Int → Prop) (f f' : Nat → Nat → Nat) :=
  ∀ i≤5, ∃ p, allow p ∧ PortionPhase b (g+i:Nat) 0 (b^(h+1)) (f i) p ∧
    PortionPhase b (g+i:Nat) 0 (b^(h+1)) (f' i) p

def Meet (b h : Nat) (f f' : Nat → Nat → Nat) :=
  ∃ i≤5, ∃ t≤b^(h+1), f i t=f' i t

theorem Word.through (z : Word b h d g 1 L allow x) (hb : 128≤b)
    (law : Merges b (g+1) allow h) (fit : 3≤b-d)
    (small : Small b h x) :
    ExactPortion b (g+1:Nat) 0 (2*b^h) x := by
  have stop : 2*b^h≤b^(h+1) := by
    rw [Nat.pow_succ'];exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨p,ok,ph⟩ := z.phase
  apply z.ordinary stop
  intro i l hi
  apply Nat.lt_of_not_ge;intro hit
  obtain ⟨s,u,c⟩ := crossing l (by omega) hit
  have bound := law.below (by omega : s≤2*b^h) small (z.ordinary c.right c.before)
    ok (ph.restrict (Nat.le_refl _) c.right)
  exact Nat.not_lt.mpr (Nat.le_trans (Nat.mul_le_mul_right _ fit) c.atLevel) bound

theorem Aligned.small (align : Aligned b h g allow f f')
    (fit : 3≤b-d) (left : Six b h d g L allow f) (right : Six b h d g L allow f')
    (law : Merges b (g+1) allow h) (one : Small b h (f 1)) (two : Small b h (f' 1)) :
    Meet b h f f' := by
  have hb := left.setup.base
  have stop : 2*b^h≤b^(h+1) := by
    rw [Nat.pow_succ'];exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨p,ok,l,r⟩ := align 1 (by decide)
  exact ⟨1,by decide,2*b^h,stop,law.join one two
    ((left.word 1 (by decide)).through hb law fit one)
    ((right.word 1 (by decide)).through hb law fit two) ok
    (l.restrict (Nat.le_refl _) stop) (r.restrict (Nat.le_refl _) stop)⟩

end Classification.General.PreFast.Sync

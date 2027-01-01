import Classification.General.PreWrapSetup

/-! The first crossing and a possible next crossing, allowing an initial hit. A high initial state forces a strict time inequality. -/
namespace Classification.General.PreFast.Sync
open Matched
open Physical.Pre.Outer (Cost)
variable {b g k h n l m i j J V K L d w t lo hi u v R M H s q a T W C e B N U P Y X Z I J' Y' F G : Nat}
  {allow : Int → Prop} {p π A : Int} {x y : Nat → Nat} {f : Nat → Nat → Nat}

structure Cross (b h d : Nat) (x : Nat → Nat) (l t : Nat) : Prop where
  left : l≤t
  right : t≤b^(h+1)
  atLevel : pivot b h d≤x t
  before : ∀ i, l≤i → i<t → x i<pivot b h d

def Last (b h d : Nat) (x : Nat → Nat) (t : Nat) :=
  ∀ i, t<i → i≤b^(h+1) → x i<pivot b h d

def High (b h d q v : Nat) := (b-d-(q-1))*b^(h+1)≤v

theorem crossing (l : lo≤t) (u : t≤b^(h+1)) (top : pivot b h d≤x t) :
    ∃ i≤t, Cross b h d x lo i := by
  by_cases hit : pivot b h d≤x lo
  · exact ⟨lo,l,Nat.le_refl _,by omega,hit,by intros;omega⟩
  obtain ⟨i,left,right,w,all⟩ := WidePrice.crossing l (Nat.lt_of_not_ge hit) top
  exact ⟨i,right,Nat.le_of_lt left,by omega,w,all⟩

theorem another (h' : ¬Last b h d x t) :
    ∃ i, Cross b h d x (t+1) i := by
  apply Classical.byContradiction
  intro none
  apply h'
  intro i l u
  apply Nat.lt_of_not_ge
  intro hit
  obtain ⟨j,_,e⟩ := crossing l u hit
  exact none ⟨j,e⟩

namespace Frame
variable (r : Frame b h d g q L allow x)
include r

theorem power : 2<b^h ∧ (b-d)*b^h+1<b^(h+1) ∧ 2≤b^(h+1) := by
  have hb := r.setup.base
  have := r.setup.long
  have := r.digit
  have := pow_grows (by omega : 2≤b) h
  have := Nat.mul_le_mul_right (b^h) (by omega : b-d+1≤b)
  rw [Nat.succ_mul,← Nat.pow_succ',Nat.succ_eq_add_one] at this
  omega

theorem first : ∃ t, Cross b h d x 0 t ∧ t≤(b-d)*b^h+1 := by
  obtain ⟨T,W,st⟩ := r.setup.stage
  obtain ⟨t,l,hit⟩ := r.word.reach (by have := r.digit;omega) r.top st
    r.setup.uniform r.price (Nat.le_trans r.fit (Nat.sub_le _ _))
  obtain ⟨i,small,c⟩ := crossing (Nat.zero_le t) (by have := r.power;omega) hit
  exact ⟨i,c,by omega⟩

theorem high (fee : 2≤q) (init : High b h d q (x 0)) (c : Cross b h d x 0 t) :
    t<(q-1)*b^h := by
  have hb := r.setup.base
  have := r.digit
  have := r.range
  have := r.top
  have := r.fit
  have := r.setup.lo
  have := r.setup.hi
  have band : Strict.Range b ((↑(g+q:Nat):Int)+↑(b-d-(q-1):Nat)) :=
    ⟨hb,by omega,by omega⟩
  obtain ⟨i,lt,h⟩ := r.word.high hb (by have := r.setup.long;omega)
    r.setup.stable band fee r.fit (by omega) init
  by_cases early : t≤i
  · omega
  exact False.elim (Nat.not_lt.mpr h (c.before i (Nat.zero_le _) (by omega)))

theorem reset (hit : pivot b h d≤x t) (lt : t<b^(h+1)) :
    x (t+1)≤L+8*b*h ∧ x (t+1)≤b^(h+1) := by
  have hb := r.setup.base
  have := r.setup.long
  have := r.setup.hi
  have := r.fit
  have bound := r.size _ (Nat.le_of_lt lt)
  have val := r.word.step t lt
  rw [update,if_neg (Nat.not_lt.mpr hit),Chart.positive] at val
  have := digits_le_value (by omega : 2≤b) (x t-pivot b h d)
  have := Nat.mul_le_mul_right (h+1) (Nat.sub_le b 1)
  rw [Nat.mul_succ b h] at this
  have := Nat.mul_le_mul_left b (by omega : 2≤h)
  rw [Nat.mul_two] at this
  have := r.width
  rw [Nat.mul_assoc 8]
  unfold bill at bound
  rw [Nat.mul_assoc 8] at this
  omega
end Frame

end Classification.General.PreFast.Sync

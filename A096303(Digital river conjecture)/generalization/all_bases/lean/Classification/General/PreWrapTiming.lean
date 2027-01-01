import Classification.General.PreWrapHits

/-! The three timing tests exclude an early first hit, two closely spaced hits, and excessive motion after the last reset. -/
namespace Classification.General.PreFast.Sync
open Matched
open Physical.Pre.Outer (Cost)
variable {b g k h n l m i j J V K L d w t lo hi u v R M H s q a T W C e B N U P Y X Z I J' Y' F G : Nat}
  {allow : Int → Prop} {p π A : Int} {x y : Nat → Nat} {f : Nat → Nat → Nat}

/-- Two first-hit exclusions and one post-reset exclusion. -/
structure Timing (b d a t m : Nat) : Prop where
  fee : a≤b-d
  start : Grid.Valid b a 0 t (moderate b) (b-d) false
  separate : Grid.Valid b a 0 (t+1) 1 (b-d) false
  finish : Grid.Valid b a t b 1 m true
  low : m≤moderate b
  fit : m≤b-d

/-- Test for the last price in a list of words. -/
structure Limit (b d a j m : Nat) : Prop where
  start : Grid.Valid b a 0 j m (b-d) false
  separate : Grid.Valid b a 0 (j+1) 1 (b-d) false
  long : b≤2*j

def HighOr (b h d q m v : Nat) := High b h d q v ∨ v<m*b^(h+1)

namespace Frame
variable (r : Frame b h d g q L allow x)
include r

theorem late_start (fee : q≤a) (test : Grid.Valid b a 0 j m (b-d) false)
    (init : x 0≤m*b^(h+1)) (c : Cross b h d x 0 t) :
    j*b^h<t := by
  apply Nat.lt_of_not_ge
  intro early
  obtain ⟨p,ok,phase⟩ := r.word.phase
  have result := Grid.Bounds.block r.setup.base r.setup.grid test fee (Nat.le_trans r.fit (Nat.sub_le _ _))
    (by simp : 0*b^h≤0) (Nat.zero_le _) early init
    (r.word.ordinary c.right c.before) ok (phase.restrict (Nat.le_refl _) c.right)
  exact Nat.not_lt.mpr c.atLevel result

theorem separated (fee : q≤a) (test : Grid.Valid b a 0 (j+1) 1 (b-d) false)
    (hit : pivot b h d≤x t) (next : Cross b h d x (t+1) s) : t+1+j*b^h<s := by
  have := next.left
  have := next.right
  apply Nat.lt_of_not_ge
  intro close
  obtain ⟨p,ok,phase⟩ := r.word.phase
  have result := Grid.Bounds.duration r.setup.base r.setup.grid test fee (Nat.le_trans r.fit (Nat.sub_le _ _))
    next.left next.right close (by rw [Nat.one_mul];exact (r.reset hit (by omega)).2 :
      x (t+1)≤1*b^(h+1)) (r.word.ordinary next.right next.before) ok
    (phase.restrict (Nat.zero_le _) next.right)
  exact Nat.not_lt.mpr next.atLevel result

theorem final (fee : q≤a) (test : Grid.Valid b a 0 (j+1) 1 (b-d) false)
    (long : b≤2*j) (late : j*b^h<t) (hit : pivot b h d≤x t) :
    Last b h d x t := by
  apply Classical.byContradiction
  intro other
  obtain ⟨i,e⟩ := another other
  have := r.separated fee test hit e
  have := e.right
  have big := Nat.mul_le_mul_right (b^h) long
  rw [← Nat.pow_succ',Nat.succ_eq_add_one,Nat.mul_assoc 2] at big
  omega

theorem finish (fee : q≤a) (law : Timing b d a j m)
    (late : j*b^h≤t) (hit : pivot b h d≤x t) (lt : t<b^(h+1)) :
    Last b h d x t ∧ x (b^(h+1))<m*b^(h+1) := by
  obtain ⟨p,ok,phase⟩ := r.word.phase
  have all (i : Nat) (l : t<i) (u : i≤b^(h+1))
      (before : ∀ v, t+1≤v → v<i → x v<pivot b h d) :
      x i<m*b^(h+1) :=
    Grid.Bounds.block r.setup.base r.setup.grid law.finish fee (Nat.le_trans r.fit (Nat.sub_le _ _))
      (by omega : j*b^h≤t+1) l (by rw [← Nat.pow_succ'];exact u)
      (by rw [Nat.one_mul];exact (r.reset hit lt).2 : x (t+1)≤1*b^(h+1))
      (r.word.ordinary u before) ok (phase.restrict (Nat.zero_le _) u)
  have last : Last b h d x t := by
    apply Classical.byContradiction
    intro fail
    obtain ⟨s,c⟩ := another fail
    exact Nat.not_lt.mpr c.atLevel (Nat.lt_of_lt_of_le (all s c.left c.right c.before)
      (Nat.mul_le_mul_right _ law.fit))
  exact ⟨last,all _ lt (Nat.le_refl _) (fun i l u => last i l (Nat.le_of_lt u))⟩

theorem moderate_end (fee : q≤a) (law : Timing b d a j m) (init : x 0≤moderate b*b^(h+1)) :
    x (b^(h+1))<m*b^(h+1) := by
  obtain ⟨t,c,le⟩ := r.first
  exact (r.finish fee law (Nat.le_of_lt (r.late_start fee law.start init c))
    c.atLevel (by have := r.power;omega)).2

theorem second (fee : q≤a) (law : Timing b d a j m)
    (hit : pivot b h d≤x t) (later : Cross b h d x (t+1) s) (last : s<b^(h+1)) :
    x (b^(h+1))<m*b^(h+1) :=
  (r.finish fee law (by have := r.separated fee law.separate hit later;omega)
    later.atLevel last).2
end Frame

end Classification.General.PreFast.Sync

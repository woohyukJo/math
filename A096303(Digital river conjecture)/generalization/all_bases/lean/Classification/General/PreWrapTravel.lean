import Classification.General.PreWrapTiming

/-! If the first hit is early, remove its clock prefix. At or below the terminal index the next-price comparison then forces a second hit. -/
namespace Classification.General.PreFast.Sync
open Matched
open Physical.Pre.Outer (Cost)
variable {b g k h n l m i j J V K L d w t lo hi u v R M H s q a T W C e B N U P Y X Z I J' Y' F G : Nat}
  {allow : Int → Prop} {p π A : Int} {x y : Nat → Nat} {f : Nat → Nat → Nat}

namespace Frame
variable (r : Frame b h d g q L allow x)
include r


theorem suffix (cap : i<b) (l : i*b^h≤lo) (ord : lo≤hi) (right : hi≤b^(h+1))
    (past : ∀ t, lo≤t → t<hi → x t<pivot b h d) :
    ∃ p, allow p ∧ ExactPortion b (↑(g+q:Nat)-i) (lo-i*b^h) (hi-i*b^h)
        (drop (i*b^h) 0 x) ∧
      PortionPhase b (↑(g+q:Nat)-i) (lo-i*b^h) (hi-i*b^h) (drop (i*b^h) 0 x) p := by
  have hb := r.setup.base
  obtain ⟨p,ok,phase⟩ := r.word.phase
  have path := r.word.ordinary right past
  have run := drop_top (q:=i) (by omega : 2≤b) (by omega : 1≤h+1) path
    (show i*b^(h+1-1)≤lo from l) right
  have tag := drop_top_phase (q:=i) (by omega : 2≤b) (by omega : 1≤h+1) cap
    path (phase.restrict (Nat.zero_le _) right) ord l right
  simp only [Nat.add_sub_cancel] at run tag
  exact ⟨_,r.setup.rot _ (Nat.dvd_mul_left _ _) p ok,run,tag⟩

theorem full : (q-1)*b^h+(b-(q-1))*b^h=b^(h+1) := by
  have := r.fit
  rw [← Nat.add_mul,Nat.add_sub_of_le (by omega : q-1≤b),← Nat.pow_succ']

theorem force (early : t<(q-1)*b^h) (small : q≤d) :
    ∃ i, i≤(q-1)*b^h+(b-d)*b^h+1 ∧ Cross b h d x (t+1) i := by
  let J := (q-1)*b^h
  let T := J+(b-d)*b^h+1
  have hb := r.setup.base
  have := r.digit
  have := r.top
  have := r.price
  have time : T≤b^(h+1) := by
    have z := Nat.mul_le_mul_right (b^h) (by omega : (q-1)+(b-d)+1≤b)
    rw [Nat.succ_mul,Nat.add_mul,← Nat.pow_succ',Nat.succ_eq_add_one] at z
    have := r.power
    unfold T J;omega
  apply Classical.byContradiction
  intro none
  have under (i : Nat) (l : J≤i) (u : i<T) : x i<pivot b h d := by
    apply Nat.lt_of_not_ge
    intro over
    obtain ⟨j,hj,c⟩ := crossing (by unfold J at l;omega : t+1≤i) (by omega) over
    exact none ⟨j,by change j≤T;omega,c⟩
  have le : J≤T := by unfold T;omega
  obtain ⟨p,ok,run,tag⟩ := r.suffix (by omega : q-1<b) (Nat.le_refl J) le time under
  have price : (↑(g+q:Nat):Int)-↑(q-1:Nat)=↑(g+1:Nat) := by omega
  rw [price,Nat.sub_self,show T-(q-1)*b^h=(b-d)*b^h+1 by unfold T J;omega] at run tag
  obtain ⟨U,W,st⟩ := r.setup.stage
  have start : March.Start b h 0 0 (drop J 0 x) := by
    simp only [March.Start,March.z,Nat.zero_add,Nat.zero_mul];omega
  obtain ⟨i,l,u,hit⟩ := March.reach (x:=drop J 0 x) (i:=0) (q:=0) (j:=b-d) st
    (r.setup.uniform 1 (by omega) (by omega)) ok (by omega) (by omega) (by omega)
    (by rw [Nat.zero_mul];exact run) (by rw [Nat.zero_mul];exact tag) start
  simp only [Nat.add_zero,drop,Nat.sub_zero] at hit
  obtain ⟨j,hj,pass⟩ := crossing (by omega : t+1≤(q-1)*b^h+i)
    (by unfold T J at time;omega) (show pivot b h d≤x ((q-1)*b^h+i) from hit)
  exact none ⟨j,by omega,pass⟩
end Frame

end Classification.General.PreFast.Sync

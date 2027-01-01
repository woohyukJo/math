import Classification.General.PreInsideCap

/-! In the upper reset interval three spare subcells suffice. Remove the same leading digit from the position and the time. Then apply the mesh from the first positive cut. -/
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

omit a' in
theorem reserve (high : (b-d+3)*b^h≤L)
    (hit : pivot b h d≤f 1 t) (time : t<b^(h+1))
    (last : Last b h d (f 1) t) (left : t<i) (right : i≤b^(h+1)) :
    (b-d)*b^h+2*b^h≤f 1 i := by
  have hb := z.setup.base
  have := z.setup.hi
  have := z.setup.long
  have room := z.setup.room
  rw [Nat.mul_assoc] at room
  have := Nat.le_mul_of_pos_right b (by omega : 0<h)
  have step := (z.word 1 (by decide)).step t time
  rw [update,if_neg (Nat.not_lt.mpr hit),Chart.positive] at step
  have := digits_power_bound (by omega : 2≤b) time
  have := Nat.mul_le_mul_right (h+1) (Nat.sub_le b 1)
  rw [Nat.mul_succ b h] at this
  have path := (z.word 1 (by decide)).ordinary (lo:=t+1) (Nat.le_refl _)
    (fun i l r => last i l (by omega))
  let Z := L-(b-1)*(h+1)
  rw [Nat.add_mul] at high
  have enough : b^h/4≤Z := by unfold Z;omega
  have limit : Z≤b^(h+1) := by have := z.reset;unfold Z;omega
  have keep := (ready.protect (lo:=t+1) (hi:=b^(h+1)) (f:=fun j => ↑(f 1 j))
    (by omega : (0:Int)≤↑(g+1:Nat)) limit enough time (Nat.le_refl _)
    (by dsimp only;unfold Z;omega)
    (by intro j l u _;dsimp only;rw [Int.toNat_ofNat];exact path j l u)
    i left right).2
  unfold Z at keep;omega

theorem return_level (high : (b-d+3)*b^h≤L)
    (hit : pivot b h d≤f 1 t) (time : t≤(b-d)*b^h+1)
    (last : Last b h d (f 1) t) : ∃ i, t<i ∧ i≤b^(h+1) ∧ b^(h+1)≤f 1 i := by
  apply Classical.byContradiction
  intro none
  have hb := z.setup.base
  have := z.setup.long
  have := a'.min
  have := a'.top
  have base : 2≤b := by omega
  let S := (b-d)*b^h
  let I := S+1*b^(h-1)
  let T := S+((d-1)*b^(h-1)+1)
  have scale : b*b^(h-1)=b^h := by rw [← Nat.pow_succ',show (h-1).succ=h by omega]
  have endAt : S+d*b^h=b^(h+1) := by
    unfold S;rw [← Nat.add_mul,Nat.sub_add_cancel (by omega : d≤b),← Nat.pow_succ']
  have := pow_grows base (h-1)
  have l := Nat.le_mul_of_pos_left (b^(h-1)) (by omega : 0<d-1)
  have p := Nat.mul_le_mul_right (b^(h-1)) (by omega : d-1+1≤b)
  rw [Nat.succ_mul,scale] at p
  have := Nat.le_mul_of_pos_left (b^h) (by omega : 0<d)
  have loc : t<I ∧ S≤I ∧ I≤T ∧ T≤b^(h+1) := by
    change t≤S+1 at time
    unfold I T;rw [Nat.one_mul];omega
  obtain ⟨p',ok,phase⟩ := (z.word 1 (by decide)).phase
  have path := (z.word 1 (by decide)).ordinary (lo:=I) loc.2.2.2
    (fun i l r => last i (by omega) (by omega))
  have above (i : Nat) (a : I≤i) (b' : i≤T) :=
    z.reserve ready high hit (by omega) last (by omega : t<i) (by omega)
  obtain ⟨run,tag⟩ := Physical.Pre.pivot (h:=h+1) (s:=b-d) (J:=b-d)
    base (by omega) (by omega) (by omega) loc.2.1 loc.2.2.1 loc.2.2.2
    path (phase.restrict (Nat.zero_le _) loc.2.2.2)
    (fun i a r => Nat.le_trans (Nat.le_add_right _ _) (above i a r))
    (fun i a r => Nat.lt_of_not_ge (fun over => none ⟨i,by omega,by omega,over⟩))
  simp only [Nat.add_sub_cancel,Int.add_sub_cancel] at run tag
  have left : I-S=1*b^(h-1) := Nat.add_sub_cancel_left _ _
  have right : T-S=(d-1)*b^(h-1)+1 := Nat.add_sub_cancel_left _ _
  unfold S at left right
  rw [left,right] at run tag
  have norm := z.setup.rot _ (Nat.dvd_mul_left _ (b-d)) p' ok
  obtain ⟨U,W,st⟩ := ready.inner.stage
  have start : March.Start b (h-1) 1 1 (drop S S (f 1)) := by
    have hi := above I (Nat.le_refl _) loc.2.2.1
    change S+2*b^h≤f 1 (S+1*b^(h-1)) at hi
    rw [March.Start,March.z,Nat.add_zero (1*b^(h-1)),show 1+1=2 by rfl,
      Nat.sub_add_cancel (by omega : 1≤h),drop]
    omega
  have rate := ready.inner.uniform 2 (by decide) (by omega)
  rw [show g+2=g+1+1 by rfl] at rate
  obtain ⟨i,l,u,get⟩ := March.reach (j:=d-1) st rate norm (by omega) (by omega) (by omega)
    run tag start
  rw [Nat.sub_add_cancel (by omega : 1≤d),Nat.sub_add_cancel (by omega : 1≤h)] at get
  change d*b^h≤f 1 (S+i)-S at get
  have over : d*b^h>0 := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  exact none ⟨S+i,by unfold I T at loc;omega,by unfold I T at loc;omega,by omega⟩
end Six

end Classification.General.PreFast.Sync

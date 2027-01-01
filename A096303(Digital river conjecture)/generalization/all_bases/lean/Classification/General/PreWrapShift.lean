import Classification.General.PreWrapPeak

/-! Remove the last time prefix, allowing the reset output at local clock zero, one or two. The resulting portion begins within half a subcell of the target. -/
namespace Classification.General.PreFast.Sync
open Matched
open Physical.Pre.Outer (Cost)
variable {b g k h n l m i j J V K L d w t lo hi u v R M H s q a T W C e B N U P Y X : Nat}
  {allow : Int → Prop} {p π A : Int} {x y : Nat → Nat} {f : Nat → Nat → Nat}

theorem Series.near (z : Series b h d g L allow π f)
    (late : Late b h d (f 0) s)
    (room : Cost b h) (keep : PreUnitLift.Retain b 0 (20*b) h)
    (l : s<t) (r : t≤b^(h+1)) :
    2*b^h≤2*f 0 t+b^(h-1) := by
  have := z.base
  have := z.long
  have width : b^h=b*b^(h-1) := by
    rw [← Nat.pow_succ',show (h-1).succ=h by omega]
  have q : b^h/(20*b)≤b^(h-1)/20 := by
    rw [width,Nat.mul_comm 20,← Nat.div_div_eq_div_mul,Nat.mul_div_cancel_left _ (by omega)]
    exact Nat.le_refl _
  have gap := z.gap
  have hi := z.upper
  have large := Nat.pow_le_pow_right (by omega : 0<b) (Nat.sub_le h 1)
  have debt := Nat.le_mul_of_pos_left ((b-1)*h+b) (Nat.pow_pos (by decide : 0<2) (n:=b))
  have := room.margin
  have limit : 1000*((b-1)*(h+1))≤b^(h-1) := by rw [Nat.mul_succ];omega
  let Z := L-(b-1)*(h+1)
  have enough : b^h/(20*b)≤Z := by unfold Z;omega
  have small : Z≤b^(h+1) := Nat.le_trans (by unfold Z;omega : Z≤b^h)
    (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  obtain ⟨_,after,_,run⟩ := z.reset late
  have pay := (keep (f:=fun i => ↑(f 0 i)) (lo:=s+1) (hi:=b^(h+1))
    (by omega : (0:Int)≤↑(g+d:Nat)) small enough (by omega) (Nat.le_refl _)
    (by dsimp only;unfold Z;omega) (by
      intro i l r _
      dsimp only
      rw [Int.toNat_ofNat];exact run i l r) t l r).2
  unfold Z at pay
  omega

def shift (b h : Nat) (x : Nat → Nat) := drop (edge b h) 0 x

theorem Series.shifted (z : Series b h d g L allow π f)
    (late : Late b h d (f 0) s) (rot : Rotates (b^h) allow) :
    ∃ n≤2, ∃ p, allow p ∧
      ExactPortion b ((g:Int)-↑(b-1-d:Nat)) n (b^h) (shift b h (f 0)) ∧
      PortionPhase b ((g:Int)-↑(b-1-d:Nat)) n (b^h) (shift b h (f 0)) p ∧
      ∀ i≥n, s<edge b h+i := by
  let a := max (s+1) (edge b h)
  have hb := z.base
  have := z.cap
  have := late.before
  have eq := edge_eq (by omega : 2≤b) h
  have := z.width
  have bounds : s<a ∧ edge b h≤a ∧ a≤edge b h+2 ∧ a≤b^(h+1) := by unfold a;omega
  have path := (z.reset late).2.2.2.restrict bounds.1 (Nat.le_refl _)
  obtain ⟨p,ok,ph⟩ := z.final_word.phase
  have step := drop_top (q:=b-1) (by omega : 2≤b) (by omega : 1≤h+1) path
    (show (b-1)*b^(h+1-1)≤a from bounds.2.1) (Nat.le_refl _)
  have tag := drop_top_phase (q:=b-1) (by omega : 2≤b) (by omega : 1≤h+1)
    (by omega) path (ph.restrict (Nat.zero_le _) (Nat.le_refl _)) bounds.2.2.2
    bounds.2.1 (Nat.le_refl _)
  change ExactPortion _ _ (a-edge b h) (b^(h+1)-edge b h) (shift b h (f 0)) at step
  have cost : (↑(g+d:Nat):Int)-↑(b-1:Nat)=g-↑(b-1-d:Nat) := by omega
  rw [cost,show b^(h+1)-edge b h=b^h by omega] at step
  simp only [Nat.add_sub_cancel,cost] at tag
  rw [show b^(h+1)-(b-1)*b^h=b^h by rw [← edge];omega] at tag
  exact ⟨a-edge b h,by omega,_,rot _ (Nat.dvd_mul_left _ _) p ok,step,tag,
    fun i l => by omega⟩

end Classification.General.PreFast.Sync

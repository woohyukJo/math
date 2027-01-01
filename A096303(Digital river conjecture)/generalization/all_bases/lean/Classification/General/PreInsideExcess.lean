import Classification.General.PrePricesPlan

/-! The last portion of a word above one spatial unit. Removing a time prefix one or two digits later changes the price to g or g+1. -/
namespace Classification.General.PreFast.Sync
open Matched Prices
variable {b g k h n l m i j J V K L d w t lo hi u v M H s q a T W C e B N U Y : Nat}
  {allow : Int → Prop} {p π A : Int} {x y : Nat → Nat} {f f' : Nat → Nat → Nat}

namespace Frame
variable (r : Frame b h d g q L allow x)
include r

theorem excess (cap : i<b) (l : i*b^h≤lo) (endAt : lo≤b^(h+1))
    (start : 20*x lo≤21*b^(h+1))
    (past : ∀ t, lo≤t → t<b^(h+1) → x t<pivot b h d)
    (hit : b^(h+1)≤x (b^(h+1))) :
    ∃ j y p, j≤(b-i)*b^h ∧ 20*y j≤b^(h+1) ∧
      ExactPortion b (↑(g+q:Nat)+1-i) j ((b-i)*b^h) y ∧ allow p ∧
      PortionPhase b (↑(g+q:Nat)+1-i) j ((b-i)*b^h) y p ∧
      y ((b-i)*b^h)+b^(h+1)=x (b^(h+1)) := by
  have hb := r.setup.base
  have base : 2≤b := by omega
  have := r.setup.hi
  have := r.setup.long
  have := r.fit
  have room := r.setup.room
  rw [Nat.mul_assoc] at room
  have power := Nat.le_mul_of_pos_left (b^h) (by omega : 0<b)
  rw [← Nat.pow_succ',Nat.succ_eq_add_one] at power
  have field := Nat.mul_le_mul_left b (by omega : 1≤h)
  rw [Nat.mul_one] at field
  have jump : (b-1)*(h+1)+(g+q)≤b^(h+1)/20 := by
    have := Nat.mul_le_mul_right (h+1) (Nat.sub_le b 1)
    rw [Nat.mul_succ b h] at this;omega
  have path := r.word.ordinary (Nat.le_refl _) past
  obtain ⟨p,ok,tag⟩ := r.word.phase
  obtain ⟨j,l',last,small,above⟩ := UnitTurn.last_entry endAt
    (by omega : x lo≤b^(h+1)+b^(h+1)/20)
    (fun t a u v => by
      have := path.growth base a u v
      rw [Int.toNat_ofNat] at this;omega) hit
  have top : pivot b h d≤b^(h+2) := by
    rw [pivot,Nat.pow_succ' (n:=h+1)]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have left := Nat.le_trans l l'
  have clock (t : Nat) (a : j≤t) (u : t<b^(h+1)) :
      digits b t=digits b (i*b^h)+digits b (t-i*b^h) := by
    rw [digits_shift base,digits_small base _ cap]
    exact PreTerminal.remove base (by omega) u
  have space (t : Nat) (a : j≤t) (u : t<b^(h+1)) :
      digits b (x t)=digits b (b^(h+1))+digits b (x t-b^(h+1)) := by
    rw [WidePrice.digit_one base]
    have step := PreTerminal.remove (q:=1) (k:=h+1) base
      (by rw [Nat.one_mul];exact above _ a (by omega))
      (Nat.lt_of_lt_of_le (past t (by omega) u) top)
    rwa [Nat.one_mul] at step
  obtain ⟨seg,ph⟩ := WidePrice.strip base (path.restrict l' (Nat.le_refl _))
    (tag.restrict (Nat.zero_le _) (Nat.le_refl _)) left (Nat.le_trans left last)
    above clock space
  have eq : b^(h+1)-i*b^h=(b-i)*b^h := by rw [Nat.pow_succ',Nat.sub_mul]
  rw [coefficient,WidePrice.digit_one base,digits_shift base,digits_small base _ cap,
    Int.ofNat_one,eq] at seg ph
  refine ⟨_,_,_,by rw [← eq];omega,?_,seg,r.setup.rot _ (Nat.dvd_mul_left _ i) p ok,ph,?_⟩
  · rw [drop_eval _ _ left];omega
  rw [← eq,drop_eval _ _ (Nat.le_trans left last)];omega

theorem split_after (late : (q+1)*b^h≤t) (hit : pivot b h d≤x t)
    (lt : t<b^(h+1)) (last : Last b h d x t) :
    GoodInput b h d (q-1) (x (b^(h+1))) := by
  have := r.digit
  have := r.fit
  have := r.price
  by_cases small : x (b^(h+1))<b^(h+1)
  · exact .inr (Nat.le_trans (Nat.le_of_lt small)
      (Nat.le_mul_of_pos_left _ (by unfold moderate;omega)))
  have init := (r.reset hit lt).2
  obtain ⟨j,y,p,ord,start,path,ok,ph,eq⟩ := r.excess (i:=q+1) (by omega)
    (by omega : (q+1)*b^h≤t+1) lt (by omega) (fun i l u => last i l (by omega))
    (by omega)
  rw [show (↑(g+q:Nat):Int)+1-↑(q+1:Nat)=g by omega] at path ph
  rcases r.setup.ends (by omega : 2≤b-(q+1)) (by omega) ord start path ok ph with lo|hi
  · right
    have pay := Nat.mul_le_mul_right (b^(h+1))
      (by unfold moderate;omega : (20+3*b)+10≤10*moderate b)
    rw [Nat.add_mul,Nat.mul_assoc 10] at pay;omega
  left
  apply Nat.le_trans (Nat.mul_le_mul_right (b^(h+1))
    (by omega : b-d-(q-1-1)≤b-(q+1)))
  omega
end Frame

end Classification.General.PreFast.Sync

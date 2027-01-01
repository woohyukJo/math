import Classification.General.PreGraphThird

/-! After a low cut, remove one more clock digit than position digit. The remaining portion starts within the seven-eighths allowance at the first price. -/
namespace Classification.General.PreFast.FastGraph
open Matched Chain
open PreTerminal (Mark Seen Event)
variable {b h g k r F l i j q d n t K L U N W M lo hi u v s H T Y : Nat}
  {allow : Int → Prop} {p A π : Int} {x y : Nat → Nat} {c a e : Mark}

namespace Run
variable (run : Run b h g L allow lo hi x)
include run

theorem start (pos : 2≤i) (low : Low b h i lo x) :
    8*x (max lo (i*b^h)) ≤ 8*((i-1)*b^(h+1))+7*b^(h+1) := by
  by_cases on : lo≤i*b^h
  · rw [Nat.max_eq_right on]
    have eq : (i-1)*b^(h+1)+b^(h+1)=i*b^(h+1) := by
      rw [← Nat.succ_mul,show (i-1).succ=i by omega]
    apply Nat.le_of_not_gt
    intro high
    obtain ⟨t,c,small,seen⟩ := PreTerminal.first on
      (by omega : i*b^(h+1)≤x (i*b^h)+b^(h+1)/8)
    exact low ⟨c,by omega,t,seen⟩
  rw [Nat.max_eq_left (by omega : i*b^h≤lo)]
  have := run.init;omega

theorem strip (pos : 2≤i) (top : i<b) (time : i*b^h≤hi) (low : Low b h i lo x)
    (past : (i-1)*b^(h+1)≤x hi) (under : ∀ t, lo≤t → t<hi → x t<b^(h+2)) :
    let j := hi-i*b^h
    let y := Matched.drop (i*b^h) ((i-1)*b^(h+1)) x
    ∃ l p, l≤j ∧ 8*y l≤7*b^(h+1) ∧ ExactPortion b g l j y ∧ allow p ∧
      PortionPhase b g l j y p ∧ (∀ t, l≤t → t<j → y t<b^(h+2)) ∧
      ∀ t, l≤t → t≤j → lo≤i*b^h+t ∧ x (i*b^h+t)=(i-1)*b^(h+1)+y t := by
  have hb := run.base
  have base : 2≤b := by omega
  have endAt := run.stop
  have atStart := run.start pos low
  have small := run.small
  have fee := run.fee
  have cap : (i-1)*b^(h+1)≤b^(h+2) := by
    rw [Nat.pow_succ' (n:=h+1)]
    exact Nat.mul_le_mul_right _ (by omega)
  have order := run.order
  obtain ⟨t,st,last,init,above⟩ := UnitTurn.last_entry
    (show max lo (i*b^h)≤hi by omega)
    (by omega : x (max lo (i*b^h))≤(i-1)*b^(h+1)+7*b^(h+1)/8)
    (fun j l r prior => by
      have step := run.path.growth base (by omega : lo≤j) r (Nat.lt_of_lt_of_le prior cap)
      rw [Int.toNat_ofNat] at step;omega) past
  have left : i*b^h≤t := by omega
  have right : lo≤t := by omega
  obtain ⟨p,ok,ph⟩ := run.tag
  have clock (j : Nat) (l : t≤j) (r : j<hi) :
      digits b j=digits b (i*b^h)+digits b (j-i*b^h) := by
    rw [digits_shift base,digits_small base i top]
    exact PreTerminal.remove base (by omega) (by omega)
  have space (j : Nat) (l : t≤j) (r : j<hi) :
      digits b (x j)=digits b ((i-1)*b^(h+1))+digits b (x j-(i-1)*b^(h+1)) := by
    rw [digits_shift base,digits_small base (i-1) (by omega)]
    exact PreTerminal.remove base (above j l (by omega)) (under j (by omega) r)
  obtain ⟨seg,tag⟩ := WidePrice.strip base (run.path.restrict right (Nat.le_refl _))
    (ph.restrict right (Nat.le_refl _)) left time above clock space
  have price : coefficient b (g+1:Nat) (i*b^h) ((i-1)*b^(h+1))=g := by
    rw [coefficient,digits_shift base,digits_shift base,digits_small base _ top,
      digits_small base (i-1) (by omega)];omega
  rw [price] at seg tag
  refine ⟨_,_,Nat.sub_le_sub_right last _,?_,seg,run.rot _ (Nat.dvd_mul_left _ i) p ok,tag,?_,?_⟩
  · rw [drop_eval x _ left];omega
  · intro j l r
    have := under (i*b^h+j) (by omega) (by omega)
    unfold Matched.drop;omega
  intro j l r
  have := above (i*b^h+j) (by omega) (by omega)
  unfold Matched.drop;omega
end Run

end Classification.General.PreFast.FastGraph

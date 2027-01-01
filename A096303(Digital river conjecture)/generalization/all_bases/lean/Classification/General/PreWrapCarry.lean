import Classification.General.PreWrapTravel

/-! After a single early hit the next input is high. After a late hit and a small reset the next input is either high or moderate. -/
namespace Classification.General.PreFast.Sync
open Matched
open Physical.Pre.Outer (Cost)
variable {b g k h n l m i j J V K L d w t lo hi u v R M H s q a T W C e B N U P Y X Z I J' Y' F G : Nat}
  {allow : Int → Prop} {p π A : Int} {x y : Nat → Nat} {f : Nat → Nat → Nat}

namespace Frame
variable (r : Frame b h d g q L allow x)
include r


theorem early_high (early : t<(q-1)*b^h) (last : Last b h d x t) :
    High b h d (q-1) (x (b^(h+1))) := by
  have hb := r.setup.base
  have := r.price
  have := r.fit
  have := r.digit
  have time := r.full
  let n := b-(q-1)
  let J := (q-1)*b^h
  have limit : J≤b^(h+1) := by unfold J;omega
  obtain ⟨p,ok,run,tag⟩ := r.suffix (by omega : q-1<b) (Nat.le_refl J)
    limit (Nat.le_refl _) (fun i l u => last i (by unfold J at l;omega) (by omega))
  have price : (↑(g+q:Nat):Int)-↑(q-1:Nat)=↑(g+1:Nat) := by omega
  rw [price,Nat.sub_self,show b^(h+1)-(q-1)*b^h=n*b^h by unfold n;omega] at run tag
  obtain ⟨U,W,st⟩ := r.setup.stage
  have start : March.Start b h 0 0 (drop J 0 x) := by
    simp only [March.Start,March.z,Nat.zero_add,Nat.zero_mul];omega
  have final := March.walk (p:=p) (x:=drop ((q-1)*b^h) 0 x) (i:=0) (q:=0) (j:=n) st
    (r.setup.uniform 1 (by omega) (by omega)) ok (by unfold n;omega)
    (by omega) (by rwa [Nat.zero_mul]) (by rwa [Nat.zero_mul]) start
  simp only [March.Start,March.z,Nat.add_zero,drop,Nat.sub_zero] at final
  rw [show (q-1)*b^h+n*b^h=b^(h+1) from time] at final
  have := st.sizes
  have gap := Nat.mul_le_mul_right (b^(h+1))
    (by unfold n;omega : b-d-(q-1-1)+1≤n)
  rw [Nat.succ_mul] at gap
  unfold High;omega

theorem late_split (extra : 20*(L+8*b*h)≤b^(h+1))
    (late : q*b^h≤t) (hit : pivot b h d≤x t) (lt : t<b^(h+1)) (last : Last b h d x t) :
    High b h d (q-1) (x (b^(h+1))) ∨ x (b^(h+1))≤moderate b*b^(h+1) := by
  have hb := r.setup.base
  have := r.digit
  have := r.fit
  obtain ⟨p,ok,run,tag⟩ := r.suffix (by omega : q<b) (by omega : q*b^h≤t+1)
    lt (Nat.le_refl _) (fun i l u => last i l (by omega))
  have price : (↑(g+q:Nat):Int)-q=↑g := by omega
  have time : q*b^h+(b-q)*b^h=b^(h+1) := by
    rw [← Nat.add_mul,Nat.add_sub_of_le (by omega : q≤b),← Nat.pow_succ']
  rw [price,show b^(h+1)-q*b^h=(b-q)*b^h by omega] at run tag
  have small : 20*drop (q*b^h) 0 x (t+1-q*b^h)≤b^(h+1) := by
    rw [drop_eval _ _ (by omega),Nat.sub_zero]
    exact Nat.le_trans (Nat.mul_le_mul_left 20 (r.reset hit lt).1) extra
  have result := r.setup.ends (n:=b-q) (by omega) (by omega) (by omega : t+1-q*b^h≤(b-q)*b^h)
    small run ok tag
  simp only [drop,time,Nat.sub_zero] at result
  rcases result with low|high
  · right
    have pay := Nat.mul_le_mul_right (b^(h+1))
      (by unfold moderate;omega : 20+3*b≤10*moderate b)
    rw [Nat.mul_assoc 10] at pay;omega
  left
  have gap := Nat.mul_le_mul_right (b^(h+1)) (by have := r.price;omega : b-d-(q-1-1)+1≤b-q)
  rw [Nat.succ_mul] at gap
  unfold High;omega
end Frame

end Classification.General.PreFast.Sync

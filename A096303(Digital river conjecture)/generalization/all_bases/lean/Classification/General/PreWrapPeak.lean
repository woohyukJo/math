import Classification.General.PreWrapReset

/-! After a sufficiently late reset, any excess over the shorter power has a subcritical price and hence a linear upper bound. -/
namespace Classification.General.PreFast.Sync
open Matched
open Physical.Pre.Outer (Cost)
variable {b g k h n l m i j J V K L d w t lo hi u v R M H s q a T W C e B N U P Y X : Nat}
  {allow : Int → Prop} {p π A : Int} {x y : Nat → Nat} {f : Nat → Nat → Nat}

theorem pivot_peak {v : Nat} (digit : v≤b) (hb : 128≤b) (hh : 1≤h) (rot : Rotates (b^h) allow)
    (peak : LinearPeak b A K allow) (slot : q<b)
    (cheap : (a:Int)+↑(digits b v)-↑q ≤ A-1) (fee : a≤2*b)
    (left : q*b^h≤lo) (top : hi≤b^(h+1)) (ord : lo≤hi)
    (small : cost b K*h<b^h) (init : x lo≤v*b^h+8*b*h)
    (path : ExactPortion b a lo hi x) (ok : allow p)
    (phase : PortionPhase b a lo hi x p) : x hi≤v*b^h+cost b K*h := by
  have base : 2≤b := by omega
  have topV : v*b^h≤b^(h+1) := by rw [Nat.pow_succ'];exact Nat.mul_le_mul_right _ digit
  have diff : (b-1)*(h+1)+a≤8*b*h := by
    have := Nat.mul_le_mul_right (h+1) (Nat.sub_le b 1)
    rw [Nat.mul_succ b h] at this
    have := Nat.le_mul_of_pos_right b hh
    rw [Nat.mul_assoc 8];omega
  have bound : K*(8*b*h+1)≤cost b K*h := by
    have : 8*b*h+1≤10*b*h := by
      have := Nat.mul_pos (by omega : 0<b) hh
      rw [Nat.mul_assoc,Nat.mul_assoc];omega
    rw [cost,Nat.mul_assoc (K+1)]
    exact Nat.mul_le_mul (Nat.le_succ K) this
  induction hi using Nat.strongRecOn with
  | ind t ih =>
    by_cases high : v*b^h≤x t
    · obtain ⟨j,l,r,snap,above⟩ := UnitTurn.last_entry ord init (fun i u v under => by
        have z := path.growth base u v (Nat.lt_of_lt_of_le under topV)
        rw [Int.toNat_ofNat] at z;omega) high
      have short (i : Nat) (l' : j≤i) (r' : i<t) : x i<v*b^h+b^h := by
        have := ih i r' (by omega) (by omega)
          (path.restrict (Nat.le_refl _) (by omega)) (phase.restrict (Nat.le_refl _) (by omega))
        omega
      have clock (i : Nat) (u : j≤i) (v : i<t) :
          digits b i=digits b (q*b^h)+digits b (i-q*b^h) := by
        rw [digits_shift base,digits_small base _ slot]
        exact PreTerminal.remove base (by omega) (by omega)
      obtain ⟨seg,tag⟩ := WidePrice.strip base (path.restrict l (Nat.le_refl _))
        (phase.restrict l (Nat.le_refl _)) (by omega : q*b^h≤j) (by omega)
        above clock (fun i l r => digits_remove (k:=h) base (Nat.dvd_mul_left _ _)
          (above i l (Nat.le_of_lt r)) (short i l r))
      have price : coefficient b a (q*b^h) (v*b^h)≤A-1 := by
        rw [coefficient,digits_shift base,digits_shift base,digits_small base q slot]
        exact cheap
      have val := peak price (by omega : j-q*b^h≤t-q*b^h) seg
        (rot _ (Nat.dvd_mul_left _ _) p ok) tag
      rw [drop_eval x _ (by omega : q*b^h≤j),drop_eval x _ (by omega : q*b^h≤t)] at val
      have := Nat.mul_le_mul_left K (show x j-v*b^h+1≤8*b*h+1 by omega)
      omega
    omega

theorem tail_peak (hb : 128≤b) (hh : 1≤h) (rot : Rotates (b^h) allow)
    (peak : LinearPeak b A K allow) (slot : q<b)
    (cheap : (a:Int)+1-↑q ≤ A-1) (fee : a≤2*b)
    (left : q*b^h≤lo) (top : hi≤b^(h+1)) (ord : lo≤hi)
    (small : cost b K*h<b^h) (init : x lo≤b^h+8*b*h)
    (path : ExactPortion b a lo hi x) (ok : allow p)
    (phase : PortionPhase b a lo hi x p) : x hi≤b^h+cost b K*h := by
  have lim : 1≤b := by omega
  have val := pivot_peak lim hb hh rot peak slot (by rw [digits_small (by omega : 2≤b) 1 (by omega)];simpa using cheap : (a:Int)+↑(digits b 1)-↑q≤A-1)
    fee left top ord small (by simpa using init) path ok phase
  simpa using val

theorem Series.ceiling (z : Series b h d g L allow π f) (late : Late b h d (f 0) s)
    (rot : Rotates (b^h) allow) (peak : LinearPeak b A K allow)
    (span : 25*((g:Int)-A)≤14*(b:Int)) (digit : delay b d<b)
    (small : cost b K*h<b^h) (left : s<t) (right : t≤b^(h+1)) :
    f 0 t≤b^h+cost b K*h := by
  obtain ⟨_,_,init,seg⟩ := z.reset late
  obtain ⟨p,ok,phase⟩ := z.final_word.phase
  have := late.after
  have := z.price
  have := z.cap
  exact tail_peak z.base (by have := z.long;omega) rot peak digit
    (by unfold delay;omega : (↑(g+d:Nat):Int)+1-↑(delay b d)≤A-1)
    (by omega) (by omega) right left small init (seg.restrict (Nat.le_refl _) right) ok
    (phase.restrict (Nat.zero_le _) right)

end Classification.General.PreFast.Sync

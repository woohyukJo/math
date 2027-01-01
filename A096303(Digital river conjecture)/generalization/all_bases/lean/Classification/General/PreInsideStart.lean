import Classification.General.PreInsideSeries

/-! The comparison after a hit in word five can be started with a small excess above one word length. A larger inherited excess would force the endpoint past its permitted range. -/
namespace Classification.General.PreFast.Sync
open Matched Prices
variable {b g k h n l m i j J V K L d w t lo hi u v M H s q a T W C e B N U Y : Nat}
  {allow : Int → Prop} {p π A : Int} {x y : Nat → Nat} {f f' : Nat → Nat → Nat}

namespace Six
variable (z : Six b h d g L allow f) (a' : InnerDigit b d j m J)
include z a'

theorem excess_start (one : Only b h d 5 (f 5) t) (two : Only b h d 4 (f 4) s)
    (keep : PreUnitLift.Retain b 0 40 (h+1)) :
    20*f 5 (max (t+1) (5*b^h))≤21*b^(h+1) := by
  have hb := z.setup.base
  have small := a'.min
  have peak := a'.top
  have right : t<6*b^h := one.right
  have last := Nat.mul_le_mul_right (b^h) (by omega : 6≤b)
  rw [← Nat.pow_succ',Nat.succ_eq_add_one] at last
  have frame := z.frame a' (by decide : 1≤5) (by decide)
  by_cases after : 5*b^h≤t+1
  · rw [Nat.max_eq_left after]
    have := (frame.reset one.cross.atLevel (by omega)).2
    omega
  rw [Nat.max_eq_right (by omega : t+1≤5*b^h)]
  apply Nat.le_of_not_ge;intro too
  let E := b^(h+1)
  let Z := E+E/20
  have qty : 5*b^h+(b-5)*b^h=E := by
    unfold E;rw [← Nat.add_mul,Nat.add_sub_of_le (by omega : 5≤b),← Nat.pow_succ']
  have room : Z≤b^(h+1+1) := by
    have := Nat.mul_le_mul_right E (by omega : 2≤b)
    rw [Nat.pow_succ' (n:=h+1)]
    change Z≤b*E;unfold Z;omega
  have low : 5*b^h≤E := by omega
  have path := frame.word.ordinary (lo:=5*b^h) (Nat.le_refl E)
    (fun i l u => one.last i (by omega) (by omega))
  have above (i : Nat) (l : 5*b^h≤i) (u : i≤E) : E≤f 5 i := by
    have bound := (keep (f:=fun i => ↑(f 5 i)) (by omega : (0:Int)≤↑(g+5:Nat))
      room (by change E/40≤Z;unfold Z;omega)
      low (by unfold E;exact Nat.pow_le_pow_right (by omega) (by omega))
      (by dsimp only;unfold Z E;omega) (by
        intro j l r _
        dsimp only
        rw [Int.toNat_ofNat];exact path j l r) i l u).2
    unfold Z E at *;omega
  obtain ⟨p,ok,phase⟩ := frame.word.phase
  have seg := path.restrict (Nat.le_refl _) (Nat.le_refl _)
  have under (i : Nat) (l : 5*b^h≤i) (u : i<E) : f 5 i<b^(h+2) := by
    have bound := one.last i (by omega) (by omega)
    rw [Nat.pow_succ' (n:=h+1)]
    exact Nat.lt_of_lt_of_le bound (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  have fee (i : Nat) (l : 5*b^h≤i) (u : i<E) :
      digits b (f 5 i)=digits b E+digits b (f 5 i-E) := by
    have bound := PreTerminal.remove (q:=1) (k:=h+1) (by omega : 2≤b)
      (by rw [Nat.one_mul];exact above _ l (by omega)) (under i l u)
    rw [Nat.one_mul] at bound
    rw [show digits b E=1 from WidePrice.digit_one (by omega : 2≤b) (h+1)]
    exact bound
  have clock (i : Nat) (l : 5*b^h≤i) (u : i<E) :
      digits b i=digits b (5*b^h)+digits b (i-5*b^h) := by
    rw [digits_shift (by omega : 2≤b),digits_small (by omega) 5 (by omega)]
    exact PreTerminal.remove (by omega) l u
  obtain ⟨run,tag⟩ := WidePrice.strip (by omega : 2≤b) seg
    (phase.restrict (Nat.zero_le _) (Nat.le_refl _)) (Nat.le_refl _) low above clock fee
  have price : coefficient b (g+5:Nat) (5*b^h) E=↑(g+1:Nat) := by
    rw [coefficient,show digits b E=1 from WidePrice.digit_one (by omega : 2≤b) (h+1),
       digits_shift (by omega : 2≤b),digits_small (by omega) 5 (by omega)];omega
  rw [price,Nat.sub_self,show E-5*b^h=(b-5)*b^h by omega] at run tag
  obtain ⟨T,W,st⟩ := z.setup.stage
  let y := drop (5*b^h) E (f 5)
  have start : March.Start b h 0 0 y := by
    simp only [March.Start,March.z,Nat.zero_add,Nat.zero_mul];omega
  have final := March.walk (x:=y) (i:=0) (q:=0) (j:=b-5) st
    (z.setup.uniform 1 (by omega) (by omega))
    (z.setup.rot _ (Nat.dvd_mul_left _ 5) p ok) (by omega) (by omega)
    (by rw [Nat.zero_mul];exact run) (by rw [Nat.zero_mul];exact tag) start
  simp only [March.Start,March.z,Nat.add_zero,y,drop,qty] at final
  have upper := (z.narrow a' two).2
  rw [z.join 4 (by decide),show 4+1=5 by rfl] at upper
  have := st.sizes
  have diff := Nat.mul_le_mul_right E (by omega : b-d-3+1≤b-5)
  rw [Nat.succ_mul] at diff
  unfold E at *
  omega
end Six

end Classification.General.PreFast.Sync

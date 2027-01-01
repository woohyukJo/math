import Classification.General.PreInsideOrdinary

/-! Near the upper edge, the last word shadows the signed table at the next price through its first common observation. -/
namespace Classification.General.PreFast.Sync
open Matched Prices
variable {b g k h n l m i j J V K L d w t lo hi u v M H s q a T W C e B N U Y : Nat}
  {allow : Int → Prop} {p π A : Int} {x y : Nat → Nat} {f f' : Nat → Nat → Nat}

open PreTerminal (Mark)
variable {F : Mark → Prop} {r : Obstruction.Row}

def value (b h : Nat) (x : Nat → Nat) (t : Nat) :=
  (x t:Int)-↑(b^(h+1):Nat)

def signed (b h g : Nat) (x : Nat → Nat) :=
  PreNext.extend b (h+1) (g+1) 0 (value b h x)

def AtTop (b h : Nat) (x : Nat → Nat) :=
  -(3:Int)*↑((b-1)*(h+1):Nat)≤2*value b h x 0 ∧
    value b h x 0≤↑(PreNext.entry h)

theorem launch (hb : 2≤b) (near : AtTop b h x)
    (norm : Chart.Normal b g ⟨0,x 0⟩ p) :
    PreNext.Launch b (g+1) h p (signed b h g x) := by
  have start : PreNext.Run b (h+1) (g+1) 0 (value b h x) := by intro i l;omega
  refine ⟨?_,near.1,near.2,start.extend _⟩
  change Chart.Normal b (g+1:Nat) ⟨0,value b h x 0⟩ p
  unfold Chart.Normal at norm ⊢
  rw [← norm,Int.emod_eq_emod_iff_emod_sub_eq_zero]
  apply Int.emod_eq_zero_of_dvd
  have := mul_mod hb 1 (h+1)
  rw [Nat.one_mul] at this
  simp only [Chart.phase,value]
  rw [show (↑(x 0):Int)-↑(b^(h+1):Nat)-↑(0:Nat)+↑(g+1:Nat)-1-
    (↑(x 0)-↑(0:Nat)+↑g-1)=-(↑(b^(h+1):Nat)-↑(1:Nat)) by omega]
  exact Int.dvd_neg.mpr this

theorem Word.advance (z : Word b h d g 0 L allow x)
    (hb : 2≤b) (fit : 2≤b-d) (time : t<b^h) (small : value b h x t<↑(b^(h+1):Nat)) :
    value b h x (t+1)=PreNext.step b (h+1) (g+1) t (value b h x t) := by
  have small' := Nat.mul_le_mul_right (b^(h+1)) fit
  have top : b^h≤b^(h+1) := Nat.pow_le_pow_right (by omega) (by omega)
  unfold value at *
  have eq := z.step t (by omega)
  rw [update,if_pos (by unfold pivot;omega : x t<pivot b h d),Chart.positive] at eq
  rw [PreNext.step]
  split
  · rename_i high
    have lt : x t-b^(h+1)<b^(h+1) := by omega
    have dig := digits_prefix hb 1 _ _ lt
    rw [Nat.one_mul,Nat.add_sub_of_le (by omega : b^(h+1)≤x t),
      digits_small hb 1 hb] at dig
    rw [Chart.positive,show ((x t:Int)-↑(b^(h+1):Nat)).toNat=x t-b^(h+1) by omega]
    omega
  next neg =>
    have dig := digits_complement hb (h+1) (x t) (by omega)
    rw [show (-1-((x t:Int)-↑(b^(h+1):Nat))).toNat=b^(h+1)-1-x t by omega]
    omega

theorem Word.replay (z : Word b h d g 0 L allow x) (hb : 2≤b) (fit : 2≤b-d)
    (time : t≤b^h) (small : ∀ j<t, signed b h g x j<↑(b^(h+1):Nat)) :
    value b h x t=signed b h g x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have old := ih (by omega) (fun _ h => small _ (by omega))
    rw [z.advance hb fit time (by rw [old];exact small t (by omega)),old]
    unfold signed
    rw [PreNext.extend,if_neg (by omega : ¬t<0)]

theorem Aligned.high (align : Aligned r.b h g (Group r i) f f')
    (fit : 2≤r.b-d) (left : Six r.b h d g L (Group r i) f)
    (right : Six r.b h d g L (Group r i) f')
    (tab : PreNext.Table r i (g+1) T W N F) (large : N≤h)
    (one : AtTop r.b h (f 0)) (two : AtTop r.b h (f' 0)) :
    Meet r.b h f f' := by
  have hb := left.setup.base
  have base : 2≤r.b := by omega
  obtain ⟨p,ok,l,r'⟩ := align 0 (by decide)
  have a := launch (g:=g) base one (l 0 (Nat.le_refl _) (Nat.zero_le _))
  have c := launch (g:=g) base two (r' 0 (Nat.le_refl _) (Nat.zero_le _))
  obtain ⟨t,le,eq,prior⟩ := tab.meet large a c ok ok rfl
  have first := (left.word 0 (by decide)).replay base fit le (fun _ j => (prior _ j).1)
  have second := (right.word 0 (by decide)).replay base fit le (fun _ j => (prior _ j).2)
  have same := first.trans (eq.trans second.symm)
  unfold value at same
  exact ⟨0,by decide,t,Nat.le_trans le (Nat.pow_le_pow_right (by omega) (by omega)),by omega⟩

end Classification.General.PreFast.Sync

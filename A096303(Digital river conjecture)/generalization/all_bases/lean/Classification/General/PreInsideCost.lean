import Classification.General.PreInsideStart
import Classification.General.PrePricesSelect

/-! An unsuccessful inner word gives a terminal record in the same graph as the outer failures. Its phase is measured through the prescribed complemented prefix. -/
namespace Classification.General.PreFast.Sync
open Matched Prices
variable {b g k h n l m i j J V K L d w t lo hi u v M H s q a T W C e B N U Y : Nat}
  {allow : Int → Prop} {p π A : Int} {x y : Nat → Nat} {f f' : Nat → Nat → Nat}

open FastGraph
open PreTag (roll stamp roll_add)
open PreTerminal (Mark)
variable {P : Mark → Prop}

def tagged (b h g v : Nat) (π : Int) (f : Nat → Nat → Nat) :=
  roll b (v*b^(h+1)) (Chart.phase (g+5:Nat) ⟨b^(h+1),f 5 (b^(h+1))⟩)=π%↑(b-1)

theorem tag_of_excess (hb : 128≤b)
    (tag : tagged b h g v π f) (same : w+b^(h+1)=f 5 (b^(h+1)))
    (norm : Chart.Normal b (g+1:Nat) ⟨(b-5)*b^h,↑w⟩ p) :
    roll b (v*b^(h+1)+(b-5)*b^h) p=π%↑(b-1) := by
  unfold tagged at tag
  rw [← roll_add,← tag]
  apply PreTag.roll_congr
  rw [roll,Int.emod_emod]
  unfold Chart.Normal at norm
  dsimp only at norm
  rw [← norm,Int.emod_eq_emod_iff_emod_sub_eq_zero]
  apply Int.emod_eq_zero_of_dvd
  have dv := Int.dvd_add (mul_mod (by omega : 2≤b) (b-5) h) (Int.dvd_refl (↑(b-1:Nat):Int))
  simp only [Chart.phase]
  rw [show (w:Int)-↑((b-5)*b^h:Nat)+↑(g+1:Nat)-1-
      (↑(f 5 (b^(h+1)))-↑(b^(h+1):Nat)+↑(g+5:Nat)-1)=
      -(↑((b-5)*b^h:Nat)-↑(b-5:Nat)+↑(b-1:Nat)) by omega]
  exact Int.dvd_neg.mpr dv

theorem Six.middle (z : Six b h d g L allow f) (a' : InnerDigit b d j m J)
    (keep : PreUnitLift.Retain b 0 40 (h+1)) (tag : tagged b h g v π f)
    (bad : ¬GoodInput b h d 3 (f 3 0)) :
    ∃ p lo x, Middle b h g (b-5) (d-1) (d+2) allow p lo x ∧
      roll b (v*b^(h+1)+(b-5)*b^h) p=π%↑(b-1) := by
  obtain ⟨⟨t,one⟩,⟨s,two⟩⟩ := z.pair a' bad
  have frame := z.frame a' (by decide : 1≤5) (by decide)
  have hb := z.setup.base
  have := a'.top
  have := a'.min
  have right : t<6*b^h := one.right
  have last := Nat.mul_le_mul_right (b^h) (by omega : 6≤b)
  rw [← Nat.pow_succ',Nat.succ_eq_add_one] at last
  obtain ⟨a,c⟩ := z.narrow a' two
  rw [z.join 4 (by decide),show 4+1=5 by rfl] at a c
  have big := Nat.le_mul_of_pos_left (b^(h+1)) (by omega : 0<b-d-6)
  obtain ⟨i,y,p,ord,start,path,ok,phase,eq⟩ := frame.excess (by omega : 5<b)
    (Nat.le_max_right (t+1) (5*b^h)) (by omega)
    (z.excess_start a' one two keep) (fun j l u => one.last j (by omega) (by omega))
    (by omega)
  rw [show (↑(g+5:Nat):Int)+1-↑(5:Nat)=↑(g+1:Nat) by omega] at path phase
  have atEnd := tag_of_excess hb tag eq (phase _ ord (Nat.le_refl _))
  refine ⟨p,i,y,⟨⟨ord,start,path,ok,phase⟩,by omega,by omega,?_,?_⟩,atEnd⟩
  · rw [show b-d-6=b-5-(d+2)+1 by omega,Nat.succ_mul] at a
    omega
  rw [show b-d-3=b-5-(d-1)+1 by omega,Nat.succ_mul] at c
  omega

theorem Six.pay (z : Six b h d g L allow f) (a' : InnerDigit b d j m J)
    (keep : PreUnitLift.Retain b 0 40 (h+1)) (tag : tagged b h g v π f)
    (bad : ¬GoodInput b h d 3 (f 3 0))
    (rules : Rules b h g U allow P) (price : 10*(K+(d+2)+4)+3*b≤10*(b-5)) :
    ∃ c t, (FastGraph.transfer b h g U allow).ends K c ∧ d-1≤t ∧
      10*t<10*(d+5)+3*b ∧
      roll b (v*b^(h+1)+t*b^h) (stamp b (g+1:Nat) c)=π%↑(b-1) := by
  obtain ⟨p,lo,x,mid,eq⟩ := z.middle a' keep tag bad
  obtain ⟨i,c,left,right,width,mark,pay⟩ := mid.pay rules price
  obtain ⟨_,_,t,l,u,time,val⟩ := mark
  have hb := z.setup.base
  have atCut := PreTag.atCut (by omega : 2≤b) time (v:=x t)
    (by rw [Nat.mul_left_comm b i,← Nat.pow_succ'];exact val) (mid.passage.phase t l u)
  refine ⟨c,b-5-i,pay,by omega,by omega,?_⟩
  rw [atCut,roll_add,Nat.add_assoc,← Nat.add_mul,Nat.sub_add_cancel (by omega : i≤b-5)]
  exact eq

end Classification.General.PreFast.Sync

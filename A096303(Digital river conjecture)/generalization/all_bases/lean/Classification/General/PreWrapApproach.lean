import Classification.General.PreWrapShift

/-! After removing the time prefix, the inherited position is close enough to start at the first positive cut. The extra spatial digit leaves the price in the range of the mesh estimate. -/
namespace Classification.General.PreFast.Sync
open Matched
open Physical.Pre.Outer (Cost)
variable {b g k h n l m i j J V K L d w t lo hi u v R M H s q a T W C e B N U P Y X : Nat}
  {allow : Int → Prop} {p π A : Int} {x y : Nat → Nat} {f : Nat → Nat → Nat}

theorem approach (hb : 128≤b) (hh : 10≤h) (digit : d<b)
    (st : PreNext.Stage b (g+1) allow T W (h-3))
    (unif : Uniform b (h-3) g allow)
    (lo2 : lo≤2) (ok : allow p)
    (path : ExactPortion b ((g:Int)-↑(b-1-d:Nat)) lo (b^h) x)
    (phase : PortionPhase b ((g:Int)-↑(b-1-d:Nat)) lo (b^h) x p)
    (near : ∀ t, lo≤t → t≤b^h → 2*b^h≤2*x t+b^(h-1)) :
    ∃ t, lo≤t ∧ t≤edge b (h-1) ∧ b^h≤x t := by
  apply Classical.byContradiction
  intro missed
  have base : 2≤b := by omega
  have big := pow_grows base (h-3)
  have wide : b*b^(h-3+1)=b^(h-1) := by
    rw [← Nat.pow_succ',show (h-3+1).succ=h-1 by omega]
  have origin : (b-1)*b^(h-1)+b^(h-1)=b^h := by
    rw [← Nat.succ_mul,show (b-1).succ=b by omega,← Nat.pow_succ',show (h-1).succ=h by omega]
  let E := (b-1)*b^(h-3+1)
  have old : E+b^(h-3+1)=b^(h-1) := by
    unfold E
    rw [← Nat.succ_mul,show (b-1).succ=b by omega];exact wide
  have eq : E≤edge b (h-1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0<b)
    (by omega : h-3+1≤h-1))
  let Y := (b-1)*b^(h-3)+1
  have le : 1*b^(h-3)≤Y ∧ Y≤E := by
    have := Nat.le_mul_of_pos_left (b^(h-3)) (by omega : 0<b-1)
    have z := Nat.mul_le_mul_right (b^(h-3)) (by omega : b-1+1≤b)
    rw [Nat.succ_mul,← Nat.pow_succ',Nat.succ_eq_add_one] at z
    have := Nat.le_mul_of_pos_left (b^(h-3+1)) (by omega : 0<b-1)
    unfold Y E;omega
  have yes : ∀ t, lo≤t → t≤Y → (b-1)*b^(h-1)≤x t :=
    fun t l r => by have := near t l (by omega);omega
  have lt (t : Nat) (l : lo≤t) (r : t≤Y) : x t<b^h :=
    Nat.lt_of_not_ge (fun high => missed ⟨t,l,by omega,high⟩)
  obtain ⟨seg,tag⟩ := Physical.Pre.shift_position (h:=h) (J:=b-1)
    base (by omega) (by omega) (by omega : lo≤Y)
    (path.restrict (Nat.le_refl _) (by omega))
    (phase.restrict (Nat.le_refl _) (by omega)) yes (fun t l r => lt t l (by omega))
  rw [show (g:Int)-↑(b-1-d:Nat)+↑(b-1:Nat)=↑(g+d:Nat) by omega] at seg tag
  let y := fun t => x t-(b-1)*b^(h-1)
  have left : lo≤1*b^(h-3) := by omega
  have start : March.Start b (h-3) 1 1 y := by
    have := near (1*b^(h-3)) left (by omega)
    have more := Nat.mul_le_mul_right (b^(h-3+1)) (by omega : 4≤b)
    rw [March.Start,March.z,Nat.add_zero (1*b^(h-3)),show 1+1=2 by rfl]
    unfold y
    omega
  have rate := unif (d+1) (by omega) (by omega)
  rw [← Nat.add_assoc] at rate
  obtain ⟨t,l,r,hit⟩ := March.reach (j:=b-1) st rate ok (by omega) (by omega)
    (by omega) (seg.restrict left (Nat.le_refl Y)) (tag.restrict left (Nat.le_refl Y)) start
  rw [Nat.sub_add_cancel (by omega : 1≤b),wide] at hit
  have := lt t (by omega) r
  omega

end Classification.General.PreFast.Sync

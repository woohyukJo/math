import Classification.General.PreLongLaunch

/-! For every nonnegative offset, either the hit lies in its assigned
interval or the next word receives a small entry. -/
namespace Classification.General.PreLong

open Physical.Pre
variable {b H k K g L n i s t u v P : Nat} {c A p : Int} {allow : Int → Prop}
    {x : Nat → Nat} {X : Nat → Nat → Nat}

def Outcome (b H g K i : Nat) (c : Int) (x : Nat → Nat) : Prop :=
  (∃ t, Mark b H g K i c x t) ∨
  (∀ t ≤ b^H, x t < pivotHeight b H) ∧ x (b^H) ≤ budget b (i+1)*b^H

namespace Plan
variable (plan : Plan b H g K c allow)
include plan

theorem past (hi : 2 ≤ i) (fit : i+2 ≤ span g c)
    (word : Outer.Word b H L (coefficient g i) allow x)
    (late : limit b i*b^(H-1) < t) (stop : t ≤ b^H)
    (under : ∀ j, 0 ≤ j → j < t → x j < pivotHeight b H) :
    x t < pivotHeight b H ∧ x t ≤ budget b (i+1)*b^H := by
  have hb := plan.src.base
  have le := plan.src.span
  have props := plan.sizes (by omega) fit
  obtain ⟨_,_,_,pos,cap,room,price⟩ := props
  have index : i < b := by unfold span at fit; omega
  have scale : (i-2)*b^H+goal b i*b^H = pivotHeight b H := by
    rw [← Nat.add_mul,show i-2+goal b i=b-4 by unfold goal;unfold span at fit;omega,pivotHeight]
  have endAt : 0+(goal b i+1)*b^(H-1) < t := by
    rw [Nat.zero_add,show goal b i+1=limit b i by unfold goal limit;unfold span at fit;omega]
    exact late
  have cost : coefficient g i+↑(i-2 : Nat)-↑(0 : Nat) = ↑g := by unfold coefficient; omega
  have path : BeforeTop b (coefficient g i) (pivotHeight b H) 0 t x :=
    ⟨ordinary word stop under,under⟩
  obtain ⟨p,ok,phase⟩ := word.phase
  have peak := plan.excess (by omega : 0 < b) (by omega : i-2 < b) (Nat.zero_mul _).symm
    rfl cost price scale pos cap path stop ok (phase.restrict (Nat.le_refl _) stop)
    (Nat.le_refl _) (Nat.zero_le _) (by intro;omega) endAt
  have strict := Nat.mul_lt_mul_of_pos_right room (Nat.pow_pos (n := H) (by omega : 0 < b))
  have cmp := Nat.mul_le_mul_right (b^H)
    (by unfold budget;omega : 10*(i-2)+20+3*b ≤ 10*budget b (i+1))
  rw [Nat.mul_assoc 10] at cmp strict
  have test := Nat.le_trans peak cmp
  rw [Nat.add_assoc,Nat.add_mul,Nat.mul_assoc 10] at peak
  omega

theorem decision (hi : 2 ≤ i) (fit : i+2 ≤ span g c)
    (word : Outer.Word b H L (coefficient g i) allow x)
    (cap : 10*L+3*b^(H-1) ≤ 10*b^H) (low : x 0 ≤ budget b i*b^H) :
    Outcome b H g K i c x := by
  have hb := plan.src.base
  have init : x 0 < pivotHeight b H := Nat.lt_of_le_of_lt low
    (Nat.mul_lt_mul_of_pos_right (plan.sizes (by omega) fit).1 (Nat.pow_pos (by omega)))
  by_cases seen : ∃ t ≤ b^H, pivotHeight b H ≤ x t
  · obtain ⟨t,ht,hit⟩ := seen
    obtain ⟨j,l,u,big,prior⟩ := WidePrice.crossing (Nat.zero_le t) init hit
    have time : j ≤ limit b i*b^(H-1) := by
      apply Nat.le_of_not_gt
      intro late
      exact Nat.not_le_of_gt (plan.past hi fit word late (by omega) prior).1 big
    exact Or.inl ⟨j,plan.mark (by omega) fit word cap (by omega) low (Nat.le_of_lt l) time big⟩
  have under (j : Nat) (e : j ≤ b^H) : x j < pivotHeight b H :=
    Nat.lt_of_not_ge fun h => seen ⟨j,e,h⟩
  exact Or.inr ⟨under,(plan.past hi fit word (plan.stop i) (Nat.le_refl _)
    (fun j _ h => under j (Nat.le_of_lt h))).2⟩

theorem carry (hi : 1 ≤ i) (fit : i+2 ≤ span g c)
    (mark : Mark b H g K i c x t) :
    x (b^H) ≤ budget b (i+1)*b^H := by
  have := plan.sizes hi fit
  have endAt := Nat.lt_of_le_of_lt mark.soon (plan.stop i)
  have endValue := (mark.post _ endAt (Nat.le_refl _)).1
  have small := plan.room.fit
  have big := Nat.mul_le_mul_right (b^H) (by unfold budget;omega : 2 ≤ budget b (i+1))
  omega

theorem input2 (run : Run b H g L n c allow X) : X 2 0 ≤ budget b 2*b^H := by
  have first := run.first
  have fit := run.last
  have hb := plan.src.base
  have hg := plan.src.high
  have prior := plan.prepare (run.word 0 (by omega)) run.top run.start (run.live 0 (by omega))
  have bound := plan.room.bound (run.word 0 (by omega))
    (show coefficient g 0 ≤ ↑b by unfold coefficient;omega) run.top run.start (Nat.le_refl _)
  have join : X 1 0 = X 0 (b^H) := run.join 0 (by omega)
  rw [← join] at prior bound
  obtain ⟨t,ht,ht',hit⟩ := plan.force_word (by decide : 1 ≤ 2)
    (run.word 1 (by omega)) (run.live 1 (by omega))
  have used : ∃ s ≤ t, X 1 s ≤ budget b 1*b^H := by
    rcases prior with low|high
    · exact ⟨0,Nat.zero_le _,low⟩
    have space := plan.room.fit
    have ok := (plan.sizes (by decide : 1 ≤ 1) (by omega)).2.2.2.2.2.2
    have reset := plan.room.reset (run.word 1 (by omega)) ok run.top bound
      (by omega : 0 < b^H) high
    have pos := Nat.pow_pos (n := H-1) (by omega : 0 < b)
    have rhs := Nat.le_mul_of_pos_left (b^H) (by unfold budget;omega : 0 < budget b 1)
    exact ⟨1,by rw [show 2-1=1 by decide,Nat.one_mul] at ht; omega,Nat.le_trans reset rhs⟩
  obtain ⟨s,hs,low⟩ := used
  have mark := plan.mark (by decide : 1 ≤ 1) (by omega) (run.word 1 (by omega))
    run.top bound low hs ht' hit
  rw [show X 2 0 = X 1 (b^H) from run.join 1 (by omega)]
  exact plan.carry (by decide : 1 ≤ 1) (by omega) mark

end Plan
end Classification.General.PreLong

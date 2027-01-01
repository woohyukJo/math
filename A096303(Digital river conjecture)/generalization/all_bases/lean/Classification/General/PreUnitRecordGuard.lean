import Classification.General.PreUnitRecordMarks

/-! The complement around b^(k+1) has coefficient -a. The relative
reverse bound ensures that the segment of a link stays high enough
to subtract any prefix up to (b-2)*b^k. -/
namespace Classification.General.PreUnitRecord.Stage
open PreTerminal

variable {b k L U lo hi : Nat} {a : Int} {allow : Int → Prop} {x : Nat → Nat}

private def debt (b k : Nat) (x : Nat → Nat) (s : Nat) :=
  b^(k+1)-1-x (b^(k+1)-s)

private theorem reverse (hb : 2 ≤ b)
    (path : BeforeTop b a (b^(k+1)) lo hi x) (stop : hi ≤ b^(k+1)) :
    Reverse.Segment b (-a) 0 (b^(k+1)-hi) (b^(k+1)-lo) (debt b k x) := by
  intro s l u
  let t := b^(k+1)-1-s
  have left : lo ≤ t := by unfold t; omega
  have right : t < hi := by unfold t; omega
  have time := digits_complement hb (k+1) t (by omega)
  rw [show b^(k+1)-1-t=s by unfold t; omega] at time
  have step := path.portion t left right
  have state := digits_complement hb (k+1) _ (path.below t left right)
  have now : debt b k x s = b^(k+1)-1-x (t+1) := by
    unfold debt
    rw [show b^(k+1)-s=t+1 by unfold t; omega]
  by_cases low : debt b k x s ≤ 0
  · exact .inl low
  have prev : debt b k x (s+1) = b^(k+1)-1-x t := by
    unfold debt
    rw [show b^(k+1)-(s+1)=t by unfold t; omega]
  unfold Chart.positive at step
  exact .inr ⟨b^(k+1)-1-x t,Nat.le_of_eq prev.symm,by omega⟩

theorem guard (h : Stage b a allow L U k) (path : BeforeTop b a (b^(k+1)) lo hi x)
    (ord : lo ≤ hi) (stop : hi ≤ b^(k+1))
    (initial : b^(k+1) ≤ x lo+b^k+gap b U (k+2)) :
    b^(k+1) ≤ x hi+2*b^k := by
  have seg := reverse h.hb path stop
  have start : debt b k x (b^(k+1)-lo) ≤ floor b L U k := by
    unfold debt floor
    rw [Nat.sub_sub_self (by omega : lo ≤ b^(k+1))]
    omega
  have bound := h.back (Nat.sub_le_sub_left ord _) (seg.weaken (Int.le_refl _) (Nat.zero_le _)) start
  unfold debt at bound
  rw [Nat.sub_sub_self stop] at bound
  omega

end Classification.General.PreUnitRecord.Stage

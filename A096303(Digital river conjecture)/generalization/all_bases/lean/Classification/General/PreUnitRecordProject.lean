import Classification.General.PreUnitRecordGap

/-! Projection of the last portion into one cell. The event keeps
its lead, gain and deficit. Applying projection in the last and
penultimate cells gives inheritance and a deterministic predecessor. -/
namespace Classification.General.PreUnitRecord.Stage
open Matched PreTerminal

variable {b k L U q lo hi : Nat} {a p : Int} {allow : Int → Prop}
  {x : Nat → Nat} {c : Mark}
variable (h : Stage b a allow L U k)
include h

theorem project (pos : 1 ≤ q) (hq : q < b)
    (path : ExactPortion b a lo hi x) (ok : allow p) (tag : PortionPhase b a lo hi x p)
    (small : x lo ≤ b^(k-1)) (miss : Tight b U (k+1) c)
    (event : Event ((q+1)*b^k) ((q+1)*b^k) lo hi x c) :
    Record b a allow L U k c := by
  have ord := event.ord
  have clock := event.clock
  have value := event.value
  have short : c.miss ≤ gap b U (k+2) := Nat.le_trans miss (gap_mono b U (by omega))
  have time := h.past hq path ok tag small ord (by omega)
  have minY := Nat.le_mul_of_pos_left (b^k) pos
  have size := h.small
  have room := h.part
  have hit : q*b^k ≤ x hi := by rw [Nat.succ_mul] at value; omega
  let s := max lo (q*b^k)
  have ls : lo ≤ s := Nat.le_max_left _ _
  have us : s ≤ hi := by unfold s; omega
  have start : q*b^k ≤ s := Nat.le_max_right _ _
  have init : x s ≤ q*b^k+entry b L k := by
    by_cases before : lo ≤ q*b^k
    · rw [show s=q*b^k by unfold s; omega]
      exact (h.cap hq (path.restrict (Nat.le_refl _) (Nat.le_of_lt time)) ok
        (tag.restrict (Nat.le_refl _) (Nat.le_of_lt time)) before (Nat.le_refl _) small).2 pos
    rw [show s=lo by unfold s; omega]
    omega
  have top : (q+1)*b^k ≤ b^(k+1) := by
    rw [Nat.pow_succ']; exact Nat.mul_le_mul_right _ hq
  have run : BeforeTop b a (b^(k+1)) lo hi x :=
    ⟨path,fun t l u => Nat.lt_of_lt_of_le (event.below t l u) top⟩
  obtain ⟨i,l,u,snap,above⟩ := run.excess_start h.hb ls us (Nat.le_refl _)
    init (Nat.le_trans h.jump tinyEntry) hit
  have left := Nat.le_trans start l
  have first := Nat.le_trans ls l
  have moved := shift h.hb (path.restrict first (Nat.le_refl _)) left (by omega) above
    (fun t lt ut => run.below t (Nat.le_trans first lt) ut)
  have norm := (tag.restrict first (Nat.le_refl _)).matched left (Nat.le_of_lt time) above
  refine ⟨miss,_,_,_,_,?_,moved,h.phase ok q,norm,?_,?_,?_,event.kind,?_⟩
  · rw [drop_eval x _ left]
    omega
  · omega
  · rw [Nat.succ_mul] at clock
    omega
  · rw [drop_eval x _ (Nat.le_of_lt time)]
    rw [Nat.succ_mul] at value
    omega
  intro t l' u'
  have := event.below (q*b^k+t) (by omega) (by omega)
  rw [Nat.succ_mul] at this
  unfold drop
  omega

theorem inheritMark (present : Record b a allow L U (k+1) c) (tight : Tight b U (k+1) c) :
    Record b a allow L U k c := by
  obtain ⟨_,lo,hi,x,p,init,path,ok,tag,event⟩ := present
  have hb := h.base
  have := h.small
  apply h.project (q:=b-1) (by omega) (by omega) path ok tag (by omega) tight
  rw [Nat.sub_add_cancel (by omega : 1 ≤ b),← Nat.pow_succ']
  exact event

theorem predecessor (present : Record b a allow L U (k+1) c) :
    ∃ y, Record b a allow L U k y ∧ Tight b U k y ∧ Link b a k y c := by
  obtain ⟨miss,lo,hi,x,p,init,path,ok,tag,event⟩ := present
  have hb := h.base
  have size := h.small
  have small : x lo ≤ b^(k-1) := by omega
  have value := event.value
  have clock := event.clock
  change c.miss ≤ gap b U (k+2) at miss
  have near : b^(k+1) ≤ x hi + gap b U (k+2) := by omega
  have time := h.past (q:=b-1) (by omega) path ok tag small event.ord (by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ b),← Nat.pow_succ']
    exact near)
  have pos := h.penultimate ⟨path,event.below⟩ ok tag event.ord
    (Nat.le_of_lt time) (by omega) near
  have start : lo ≤ (b-1)*b^k := by
    apply Nat.le_of_not_gt
    intro late
    rw [Nat.max_eq_left (Nat.le_of_lt late)] at pos
    have := Nat.le_mul_of_pos_left (b^k) (by omega : 0 < b-1)
    have := gap_mono b U (by omega : k ≤ k+2)
    have := h.part
    omega
  rw [Nat.max_eq_right start] at pos
  obtain ⟨t,y,tight,prev⟩ := first start pos
  have stop := prev.clock
  have under : t ≤ hi := by omega
  refine ⟨y,?_,tight,t,hi,x,prev.clock,prev.value,path.restrict prev.ord (Nat.le_refl _),?_⟩
  · apply h.project (q:=b-2) (by omega) (by omega)
      (path.restrict (Nat.le_refl _) under) ok (tag.restrict (Nat.le_refl _) under)
      small (Nat.le_trans tight (gap_mono b U (by omega : k ≤ k+1)))
    rw [show b-2+1=b-1 by omega]
    exact prev
  rw [← Nat.pow_succ']
  exact ⟨under,event.clock,event.value,event.kind,fun j l u => event.below j (Nat.le_trans prev.ord l) u⟩

end Classification.General.PreUnitRecord.Stage

import Classification.General.PreTerminalCell
import Classification.General.PreTerminalGap
import Classification.General.PreTerminalRecord

/-! At successive orders the penultimate cut gives a tight predecessor
and the last cell inherits any tight mark. Together with determinism
these two implications give stabilization at the original order. -/
namespace Classification.General.PreTerminal
open Matched Projection

variable {b k L U q lo hi : Nat} {d g p : Int} {allow : Int → Prop}
    {x : Nat → Nat} {c : Mark}

namespace Stage

variable (h : Stage b g d allow L U k)
include h

theorem past (hq : q < b)
    (path : ExactPortion b g lo hi x) (ok : allow p) (phase : PortionPhase b g lo hi x p)
    (small : 20*x lo ≤ b^(k+1)) (ord : lo ≤ hi)
    (near : (q+1)*b^(k+1) ≤ x hi + gap b U (k+2)) : q*b^k < hi := by
  apply Nat.lt_of_not_ge
  intro short
  have := (h.cap (Nat.le_of_lt hq) path ok phase ord short small).1
  have := h.small
  rw [Nat.succ_mul] at near
  omega

/-- Project an endpoint from the (q+1)-st simple cut to the first
cut by using only the final contiguous segment above qB. -/
theorem project_at (pos : 1 ≤ q) (hq : q < b)
    (path : ExactPortion b g lo hi x) (ok : allow p) (phase : PortionPhase b g lo hi x p)
    (miss : Tight b U (k+1) c)
    (a : Event ((q+1)*b^k) ((q+1)*b^(k+1)) lo hi x c)
    (time : q*b^k < hi) (initial : x (max lo (q*b^k)) ≤ q*b^(k+1)+entry b L k) :
    Record b g allow L U k c := by
  have ord := a.ord
  have clock := a.clock
  have value := a.value
  have short : c.miss ≤ gap b U (k+2) :=
    Nat.le_trans miss (gap_mono b U (by omega : k+1 ≤ k+2))
  have minY := Nat.le_mul_of_pos_left (b^(k+1)) pos
  have size := h.small
  have hit : q*b^(k+1) ≤ x hi := by rw [Nat.succ_mul] at value; omega
  let s := max lo (q*b^k)
  have ls : lo ≤ s := Nat.le_max_left _ _
  have us : s ≤ hi := by unfold s; omega
  have start : q*b^k ≤ s := Nat.le_max_right _ _
  have init : x s ≤ q*b^(k+1)+entry b L k := initial
  have top : q*b^(k+1) ≤ b^(k+2) := by
    rw [Nat.pow_succ' (n:=k+1)]
    exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨i,l,u,snap,above⟩ := UnitTurn.last_entry us init
    (fun j jl ju low => by
      have := path.growth h.hb (by omega) ju (Nat.lt_of_lt_of_le low top)
      have := h.jump
      have := fresh b L k
      omega) hit
  have left := Nat.le_trans start l
  have moved := h.reach (path.restrict (Nat.le_trans ls l) (Nat.le_refl _))
    left (by omega : hi ≤ (q+1)*b^k) hq above (fun t lt ut => a.below t (by omega) ut)
  have norm := tag h.hb (phase.restrict (Nat.le_trans ls l) (Nat.le_refl _)) left u above
  refine ⟨miss,_,_,_,_,?_,moved,h.phase ok q,norm,?_,?_,?_,a.kind,?_⟩
  · rw [drop_eval x _ left]
    omega
  · omega
  · rw [Nat.succ_mul] at clock
    omega
  · rw [drop_eval x _ (Nat.le_of_lt time)]
    rw [Nat.succ_mul] at value
    omega
  intro t l' u'
  have := a.below (q*b^k+t) (by omega) (by omega)
  rw [Nat.succ_mul] at this
  unfold drop
  omega

theorem project (pos : 1 ≤ q) (hq : q < b)
    (path : ExactPortion b g lo hi x) (ok : allow p) (phase : PortionPhase b g lo hi x p)
    (small : 20*x lo ≤ b^(k+1)) (miss : Tight b U (k+1) c)
    (a : Event ((q+1)*b^k) ((q+1)*b^(k+1)) lo hi x c) :
    Record b g allow L U k c := by
  have := a.value
  have short := Nat.le_trans miss (gap_mono b U (by omega : k+1 ≤ k+2))
  have time := h.past hq path ok phase small a.ord (by omega)
  apply h.project_at pos hq path ok phase miss a time
  by_cases before : lo ≤ q*b^k
  · rw [Nat.max_eq_right before]
    exact (h.cap (Nat.le_of_lt hq)
      (path.restrict (Nat.le_refl _) (Nat.le_of_lt time)) ok
      (phase.restrict (Nat.le_refl _) (Nat.le_of_lt time))
      before (Nat.le_refl _) small).2 pos
  rw [Nat.max_eq_left (by omega : q*b^k ≤ lo)]
  have := Nat.le_mul_of_pos_left (b^(k+1)) pos;omega

theorem inheritMark (present : Record b g allow L U (k+1) c) (tight : Tight b U (k+1) c) :
    Record b g allow L U k c := by
  obtain ⟨_,lo,hi,x,p,init,path,ok,phase,a⟩ := present
  have hb := h.base
  have := h.small
  apply h.project (q:=b-1) (by omega) (by omega) path ok phase (by omega) tight
  rw [Nat.sub_add_cancel (by omega : 1 ≤ b),← Nat.pow_succ',← Nat.pow_succ' (n:=k+1)]
  exact a

theorem predecessor (present : Record b g allow L U (k+1) c) :
    ∃ y, Record b g allow L U k y ∧ Tight b U k y ∧ Link b g k y c := by
  obtain ⟨miss,lo,hi,x,p,init,path,ok,phase,a⟩ := present
  have hb := h.base
  have size := h.small
  have small : 20*x lo ≤ b^(k+1) := by omega
  have value := a.value
  have clock := a.clock
  change c.miss ≤ gap b U (k+2) at miss
  change x hi+c.miss = b^(k+2)+c.gain at value
  have near : b^(k+2) ≤ x hi + gap b U (k+2) := by omega
  have time := h.past (q:=b-1) (by omega) path ok phase small a.ord (by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ b),← Nat.pow_succ' (n:=k+1)]
    exact near)
  have good := h.penultimate path ok phase a.ord (Nat.le_of_lt time) (by omega) near
  have start : lo ≤ (b-1)*b^k := by
    apply Nat.le_of_not_gt
    intro late
    rw [Nat.max_eq_left (Nat.le_of_lt late)] at good
    have := Nat.le_mul_of_pos_left (b^(k+1)) (by omega : 0 < b-1)
    have := h.smallGap
    omega
  rw [Nat.max_eq_right start] at good
  obtain ⟨t,y,tight,event⟩ := first start good
  have stop := event.clock
  have under : t ≤ hi := by omega
  refine ⟨y,?_,tight,t,hi,x,event.clock,event.value,path.restrict event.ord (Nat.le_refl _),?_⟩
  · apply h.project (q:=b-2) (by omega) (by omega)
      (path.restrict (Nat.le_refl _) under) ok (phase.restrict (Nat.le_refl _) under)
      small (Nat.le_trans tight (gap_mono b U (by omega : k ≤ k+1)))
    rw [show b-2+1=b-1 by omega]
    exact event
  rw [← Nat.pow_succ',← Nat.pow_succ' (n:=k+1)]
  exact ⟨under,a.clock,a.value,a.kind,fun j l u => a.below j (Nat.le_trans event.ord l) u⟩

end Stage

def Stable (b : Nat) (g : Int) (allow : Int → Prop) (L U k : Nat) : Prop :=
  ∀ c, Record b g allow L U k c → ∃ y, Record b g allow L U k y ∧ Link b g k c y

theorem stabilize {N : Nat} (all : ∀ k ≥ N, Stage b g d allow L U k) :
    ∃ H ≥ N, ∀ k ≥ H, Stable b g allow L U k :=
  successors (P:=Record b g allow L U) (M:=Tight b U) (R:=Link b g)
    (all N (Nat.le_refl _)).finite (fun _ _ _ _ _ => Link.unique)
    (fun k hk _ => (all k hk).predecessor) (fun k hk _ => (all k hk).inheritMark)

end Classification.General.PreTerminal

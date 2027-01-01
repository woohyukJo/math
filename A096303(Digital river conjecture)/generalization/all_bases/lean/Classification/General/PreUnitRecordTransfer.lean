import Classification.General.PreUnitRecordStable
import Classification.General.PreUnitRecordGuard

/-! The actual path from the penultimate mark can be moved into any
simple cell after the first. Both the starting time and height are
determined by the mark, so it is also a continuation of any earlier
path with the same marked state. -/
namespace Classification.General.PreUnitRecord
open PreTerminal Matched

def Seen (b k q : Nat) (x : Nat → Nat) (t : Nat) (c : Mark) : Prop :=
  t+c.lead=q*b^k ∧ x t+c.miss=q*b^k+c.gain

def Point (b k q : Nat) (f : Nat → Int) (t : Nat) (c : Mark) : Prop :=
  t+c.lead=q*b^k ∧ f t+c.miss=↑(q*b^k : Nat)+c.gain

variable {b k L U q n lo hi : Nat} {a : Int} {allow : Int → Prop}
    {x : Nat → Nat} {c y : Mark} {f : Nat → Int}

namespace Stage
variable (h : Stage b a allow L U k)
include h

theorem extend (present : Record b a allow L U k c) (edge : Link b a k c y)
    (pos : 1 ≤ q) (hq : q < b) :
    ∃ lo hi x, Seen b k q x lo c ∧ ExactPortion b a lo hi x ∧
      Event ((q+1)*b^k) ((q+1)*b^k) lo hi x y := by
  obtain ⟨i,j,g,clock,state,path,event⟩ := edge
  have miss := Nat.le_trans present.1 (gap_mono b U (by omega : k+1 ≤ k+2))
  have ord := event.ord
  have full := event.clock
  have endval := event.value
  let m := b-1-q
  have split : (b-1)*b^k=m*b^k+q*b^k := by
    rw [← Nat.add_mul,show m+q=b-1 by unfold m; omega]
  have total : b*b^k=m*b^k+(q+1)*b^k := by
    rw [← Nat.add_mul,show m+(q+1)=b by unfold m; omega]
  have beginAt : b^(k+1) ≤ g i+b^k+gap b U (k+2) := by
    have eq : (b-1)*b^k+b^k=b^(k+1) := Projection.width h.hb k
    omega
  have finish : j ≤ b^(k+1) := by rw [Nat.pow_succ']; omega
  have first : m*b^k ≤ i := by
    have := (h.data present).1
    have := Nat.le_mul_of_pos_left (b^k) pos
    omega
  have before : BeforeTop b a (b^(k+1)) i j g :=
    ⟨path,by rw [Nat.pow_succ']; exact event.below⟩
  have above (s : Nat) (l : i ≤ s) (u : s ≤ j) : m*b^k ≤ g s := by
    have bound := h.guard
      ⟨path.restrict (Nat.le_refl _) u,fun t lt ut => before.below t lt (by omega)⟩
      l (Nat.le_trans u finish) beginAt
    rw [Nat.pow_succ',total] at bound
    have := Nat.mul_le_mul_right (b^k) (by omega : 2 ≤ q+1)
    omega
  have moved := shift h.hb path first finish above before.below
  refine ⟨_,_,_,⟨by omega,?_⟩,moved,⟨by omega,by omega,?_,event.kind,?_⟩⟩
  · have := above i (Nat.le_refl _) ord
    rw [drop_eval g _ first]
    omega
  · have := above j ord (Nat.le_refl _)
    rw [drop_eval g _ (Nat.le_trans first ord)]
    omega
  intro t l u
  have := event.below (m*b^k+t) (by omega) (by omega)
  unfold drop
  omega

theorem transfer (present : Record b a allow L U k c) (edge : Link b a k c y)
    (pos : 1 ≤ q) (hq : q < b) (path : ExactPortion b a lo hi x)
    (seen : Seen b k q x lo c) (stop : (q+1)*b^k ≤ hi) :
    ∃ t, lo ≤ t ∧ t ≤ hi ∧ Seen b k (q+1) x t y := by
  obtain ⟨i,j,g,⟨time,value⟩,run,event⟩ := h.extend present edge pos hq
  obtain ⟨l,u⟩ := seen
  have eq : i=lo := by omega
  subst i
  have clock := event.clock
  have same := agree run path (by omega) event.ord (by omega)
  exact ⟨j,event.ord,by omega,clock,by rw [← same]; exact event.value⟩

end Stage

theorem agrees (path : ExactPortion b a lo hi x) (init : f lo = ↑(x lo))
    (steps : ∀ t, lo ≤ t → t < hi → 0 ≤ f t → f (t+1) = Chart.positive b a t (f t).toNat) :
    ∀ t, lo ≤ t → t ≤ hi → f t = ↑(x t) := by
  intro t l u
  induction t with
  | zero => rwa [show 0=lo by omega]
  | succ t ih =>
    by_cases start : t+1=lo
    · rwa [start]
    have prev := ih (by omega) (by omega)
    rw [steps t (by omega) u (by omega),prev,Int.toNat_ofNat,← path t (by omega) u]

theorem Stage.follow (h : Stage b a allow L U k)
    (present : Record b a allow L U k c) (edge : Link b a k c y)
    (pos : 1 ≤ q) (hq : q < b) (seen : Point b k q f lo c)
    (steps : ∀ t, lo ≤ t → t < (q+1)*b^k → 0 ≤ f t →
      f (t+1)=Chart.positive b a t (f t).toNat) :
    ∃ t, lo ≤ t ∧ t ≤ (q+1)*b^k ∧ Point b k (q+1) f t y ∧
      ∀ j, lo ≤ j → j ≤ t → 0 ≤ f j := by
  obtain ⟨i,j,g,⟨time,value⟩,run,event⟩ := h.extend present edge pos hq
  obtain ⟨l,u⟩ := seen
  have eq : i=lo := by omega
  subst i
  have clock := event.clock
  have same := agrees (f:=f) run (by omega)
    (fun t lt ut => steps t lt (by omega))
  have := same j event.ord (Nat.le_refl _)
  have := event.value
  exact ⟨j,event.ord,by omega,⟨clock,by omega⟩,fun t lt ut => by rw [same t lt ut]; omega⟩

end Classification.General.PreUnitRecord

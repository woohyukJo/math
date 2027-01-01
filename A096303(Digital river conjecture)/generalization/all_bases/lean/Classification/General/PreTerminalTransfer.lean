import Classification.General.PreTerminalGuard
import Classification.General.PreTerminalStabilize

/-! Move a witnessed transition from the last simple cell to any
earlier simple cell. The complement bound keeps the entire reference
segment above the removed prefix. The two exact paths agree up to
the new marked time, even for a missed target. -/
namespace Classification.General.PreTerminal
open Matched Projection

def Seen (b k q : Nat) (x : Nat → Nat) (t : Nat) (c : Mark) : Prop :=
  t+c.lead = q*b^k ∧ x t+c.miss = q*b^(k+1)+c.gain

variable {b k L U q n lo hi : Nat} {d g : Int} {allow : Int → Prop}
    {x : Nat → Nat} {c y : Mark}

namespace Stage

variable (h : Stage b g d allow L U k)
include h

theorem transfer (present : Record b g allow L U k c) (edge : Link b g k c y)
    (pos : 2 ≤ q) (hq : q < b) (path : ExactPortion b g lo hi x)
    (seen : Seen b k q x lo c) (stop : (q+1)*b^k ≤ hi) :
    ∃ t, lo ≤ t ∧ t ≤ hi ∧ Seen b k (q+1) x t y := by
  obtain ⟨i,j,f,clock,state,run,a⟩ := edge
  obtain ⟨time,value⟩ := seen
  have large := h.base
  have miss := Nat.le_trans present.1 (gap_mono b U (by omega : k+1 ≤ k+2))
  have ord := a.ord
  have full := a.clock
  have endval := a.value
  let m := b-1-q
  have split (w : Nat) : (b-1)*w = m*w+q*w := by
    rw [← Nat.add_mul,show m+q=b-1 by unfold m; omega]
  have total (w : Nat) : b*w = m*w+(q+1)*w := by
    rw [← Nat.add_mul,show m+(q+1)=b by unfold m; omega]
  have beginAt : b^(k+2) ≤ f i+b^(k+1)+gap b U (k+2) := by
    rw [Nat.pow_succ' (n:=k+1)]
    have p := Nat.succ_mul (b-1) (b^(k+1))
    rw [show (b-1).succ=b by omega] at p
    omega
  have finish : j ≤ b^(k+1) := by rw [Nat.pow_succ']; omega
  have first : i=m*b^k+lo := by rw [split] at clock; omega
  have above (s : Nat) (l : i ≤ s) (u : s ≤ j) : m*b^(k+1) ≤ f s := by
    have bound := h.guard (run.restrict (Nat.le_refl _) u) l (Nat.le_trans u finish) beginAt
    rw [Nat.pow_succ' (n:=k+1),total] at bound
    have := Nat.mul_le_mul_right (b^(k+1)) (by omega : 2 ≤ q+1)
    omega
  have moved := shift h.hb run (by omega : m*b^k ≤ i) finish above
    (fun s l u => by rw [Nat.pow_succ' (n:=k+1)]; exact a.below s l u)
  have l0 : i-m*b^k=lo := by omega
  rw [l0] at moved
  have init : drop (m*b^k) (m*b^(k+1)) f lo = x lo := by
    rw [drop,← first,show f i=m*b^(k+1)+x lo by rw [split] at state; omega,
      Nat.add_sub_cancel_left]
  have nextTime : j-m*b^k+y.lead=(q+1)*b^k := by
    rw [total] at full
    omega
  have left : lo ≤ j-m*b^k := by omega
  have right : j-m*b^k ≤ hi := by omega
  have here := agree moved path init left right
  refine ⟨_,left,right,nextTime,?_⟩
  rw [← here,drop_eval f _ (by omega)]
  have := above j ord (Nat.le_refl _)
  rw [total] at endval
  omega

theorem chain (stable : Stable b g allow L U k) (present : Record b g allow L U k c)
    (pos : 2 ≤ q) (ord : q ≤ n) (top : n ≤ b) (path : ExactPortion b g lo hi x)
    (seen : Seen b k q x lo c) (stop : n*b^k ≤ hi) :
    ∃ t y, lo ≤ t ∧ t ≤ hi ∧ Record b g allow L U k y ∧ Seen b k n x t y := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases last : q=n+1
    · have val := seen.1
      rw [← last] at stop
      exact ⟨lo,c,Nat.le_refl _,by omega,present,by rwa [← last]⟩
    have shorter := Nat.le_trans (Nat.mul_le_mul_right (b^k) (Nat.le_succ n)) stop
    obtain ⟨u,w,l,r,mark,hit⟩ := ih (by omega) (by omega) shorter
    obtain ⟨y,py,edge⟩ := stable _ mark
    obtain ⟨t,lt,rt,out⟩ := h.transfer mark edge (by omega) (by omega)
      (path.restrict l (Nat.le_refl _)) hit stop
    exact ⟨t,y,by omega,rt,py,out⟩

/-- A record at the second cut implies the high alternative at
either terminal deadline. The same reverse estimate covers both. -/
theorem highCase (stable : Stable b g allow L U k) (present : Record b g allow L U k c)
    (first : b-1 ≤ n) (last : n ≤ b)
    (path : ExactPortion b g lo (n*b^k) x) (seen : Seen b k 2 x lo c) :
    (b-2)*b^(k+1) ≤ x (n*b^k) := by
  have hb := h.base
  obtain ⟨t,y,lt,rt,presentY,_,value⟩ := h.chain stable present (by decide) (by omega)
    last path seen (Nat.le_refl _)
  have upper : n*b^k ≤ b^(k+1) := by rw [Nat.pow_succ']; exact Nat.mul_le_mul_right _ last
  have miss := Nat.le_trans presentY.1 (gap_mono b U (by omega : k+1 ≤ k+2))
  have size : b^(k+2) ≤ x t+b^(k+1)+gap b U (k+2) := by
    rw [Nat.pow_succ' (n:=k+1)]
    have := Nat.mul_le_mul_right (b^(k+1)) first
    rw [Nat.sub_mul,Nat.one_mul] at this
    omega
  have bound := h.guard (path.restrict lt (Nat.le_refl _)) rt upper size
  rw [Nat.pow_succ' (n:=k+1)] at bound
  rw [Nat.sub_mul]
  omega

end Stage

end Classification.General.PreTerminal

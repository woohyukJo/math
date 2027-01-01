import Classification.General.PreUnitLiftSuccess
import Classification.General.PreNet

/-! Represent the signed transfer by a single ordinary cell at height b^k. Both sides of the cut have the same phase in local coordinates. -/
namespace Classification.General.PreBridge
open PreUnitRecord PreUnitLift PreTerminal PreTag Matched

variable {b k L U N M w j n t s u lo hi z : Nat} {allow : Int → Prop} {a p : Int}
  {P : Mark → Prop} {c d : Mark} {x : Nat → Nat}

structure Cell (b k : Nat) (a p : Int) (c d : Mark) (x : Nat → Nat) (t : Nat) : Prop where
  hb : 128≤b
  sizes : c.lead < b^k ∧ d.lead+b^(k-1)≤b^k ∧ d.miss ≤ b^(k-1)
  init : x (b^k-c.lead)+c.miss=b^k+c.gain
  path : ExactPortion b a (b^k-c.lead) (b^k+t) x
  finish : Event (2*b^k) (2*b^k) (b^k-c.lead) (b^k+t) x d
  tag : stamp b a c = p%↑(b-1)

theorem cell (fixed : PreUnitRecord.Fixed b a allow L U N P) (stages : ∀ j≥N, Stage b a allow L U j)
    (pc : P c) (tag : stamp b a c=p%↑(b-1)) (hk : N<k) :
    ∃ d x t, P d ∧ Cell b k a p c d x t := by
  have h := stages k (by omega)
  have hn := stages N (Nat.le_refl _)
  obtain ⟨d,pd,edge⟩ := (fixed.turn k (by omega)).next c pc
  obtain ⟨lo,hi,x,⟨clock,val⟩,path,endpt⟩ := h.extend
    ((fixed.same k (by omega) c).mp pc) edge (Nat.le_refl 1) h.hb
  rw [Nat.one_mul] at clock val
  have start := (h.data ((fixed.same k (by omega) c).mp pc)).1
  have z := hn.data ((fixed.same N (Nat.le_refl _) d).mp pd)
  have pow := Nat.pow_le_pow_right (by have := h.hb;omega : 0<b) (by omega : N≤k-1)
  have miss := gap_mono b U (by omega : N+1≤N+2)
  have := hn.tiny
  have := h.part
  have := endpt.clock
  have ord : b^k+(hi-b^k)=hi := by omega
  refine ⟨d,x,hi-b^k,pd,h.base,⟨start,by omega,by omega⟩,?_,?_,?_,tag⟩
  · rwa [show b^k-c.lead=lo by omega]
  · rwa [show b^k-c.lead=lo by omega,ord]
  rwa [show b^k-c.lead=lo by omega,ord]

namespace Cell
variable (h : Cell b k a p c d x t)
include h

theorem times : b^(k-1)≤t ∧ t≤b^k := by
  have := h.sizes
  have := h.finish.clock
  omega

theorem phase (hj : j≤t) :
    Chart.Normal b a ⟨j,(x (b^k+j):Int)-b^k⟩ p := by
  have time : b^k-c.lead+c.lead=b^k := by have := h.sizes;omega
  have step := advance (by have := h.hb;omega) (h.path.restrict (Nat.le_refl _)
    (by omega : b^k+j≤b^k+t)) (by omega)
  rw [← raw_eq time h.init,show b^k+j-(b^k-c.lead)=j+c.lead by omega,
    ← roll_add,← stamp,h.tag] at step
  have eq := roll_congr (b:=b) (p:=p%↑(b-1)) (q:=p) (Int.emod_emod _ _) j
  rw [eq] at step
  have e : Chart.phase a ⟨j,(x (b^k+j):Int)-b^k⟩ = Chart.phase a ⟨b^k+j,↑(x (b^k+j))⟩ := by
    simp only [Chart.phase,Int.ofNat_add,Int.natCast_pow];omega
  unfold Chart.Normal
  rw [e];exact step

end Cell

end Classification.General.PreBridge

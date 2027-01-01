import Classification.General.PreBridgeSequence

/-! At a positive lead, the first negative deficit includes the large prefix. Each subsequent deficit retains it until clock zero. -/
namespace Classification.General.PreBridge
open PreUnitRecord PreUnitLift PreTerminal PreTag Matched

variable {b k L U N M w j n t s u lo hi z : Nat} {allow : Int → Prop} {a p : Int}
  {P : Mark → Prop} {c d : Mark} {x : Nat → Nat}

open PreNearby
variable {m v : Nat}

open Spread
variable {r e H D i : Nat} {T : Model b n} {f : Nat → Int}

namespace Cell
variable (h : Cell b k a p c d x t)
include h

theorem first (ht : 2≤t) (lead : c.lead=n+1) (hit : c.miss=0)
    (eq : (↑((b-1)*k:Nat):Int)=↑z+offset b n c.gain a) :
    x (b^k-n)+1+z=b^k := by
  have hb := h.hb
  have small := h.sizes.1
  have init := h.init
  rw [hit,Nat.add_zero] at init
  have top := h.finish.below _ (Nat.le_refl _) (by omega)
  have state := digits_prefix (by omega : 2≤b) 1 k c.gain (by omega)
  rw [Nat.one_mul,digits_small (by omega) 1 (by omega)] at state
  have time := digits_complement (by omega : 2≤b) k n (by omega)
  rw [show b^k-1-n=b^k-c.lead by omega] at time
  have step := h.path _ (Nat.le_refl _) (by omega)
  rw [Chart.positive,init,state,show b^k-c.lead+1=b^k-n by omega] at step
  unfold offset inc at eq
  omega

theorem before (ht : 2≤t) (hj : j+1≤c.lead) (neg : x (b^k-(j+1))+1+z=b^k) :
    (x (b^k-j):Int)+1+↑(inc b z)-a-↑(digits b j)=↑(b^k:Nat) := by
  have hb := h.hb
  have small := h.sizes.1
  have time := digits_complement (by omega : 2≤b) k j (by omega)
  rw [show b^k-1-j=b^k-(j+1) by omega] at time
  have value := digits_complement (by omega : 2≤b) k z (by omega)
  rw [show b^k-1-z=x (b^k-(j+1)) by omega] at value
  have step := h.path (b^k-(j+1)) (by omega) (by omega)
  rw [Chart.positive,show b^k-(j+1)+1=b^k-j by omega] at step
  unfold inc;omega

omit h in
theorem add (hb : 2≤b) (hm : m<b) (lt : v<b^r) :
    inc b (m*b^r+v)=m*b^r+inc b v+m := by
  unfold inc
  rw [digits_prefix hb _ _ _ lt,digits_small hb _ hm];omega

theorem initial (ht : 2≤t) (lead : c.lead=n+1) (hit : c.miss=0)
    (hm : m<b) (shape : Fits T m c.gain a) (low : T.lower≤v)
    (small : ∀ i≤n, T.V i v<b^r)
    (eq : (↑((b-1)*k:Nat):Int)=↑(m*b^r:Nat)+↑v+offset b n c.gain a)
    (hi : i≤n) :
    x (b^k-(n-i))+1+(m*b^r+T.V i v)=b^k := by
  induction i with
  | zero =>
    rw [Nat.sub_zero,T.base]
    exact h.first ht lead hit (by omega)
  | succ i ih =>
    have step := h.before ht (j:=n-(i+1)) (z:=m*b^r+T.V i v) (by omega)
      (by rw [show n-(i+1)+1=n-i by omega];exact ih (by omega))
    rw [add (by have := h.hb;omega) hm (small i (by omega))] at step
    have sum := T.step i (by omega) v low
    rw [shape.step,shifts,if_pos (by omega : i<n),show n-1-i=n-(i+1) by omega] at sum
    unfold inc at step
    omega
end Cell

end Classification.General.PreBridge

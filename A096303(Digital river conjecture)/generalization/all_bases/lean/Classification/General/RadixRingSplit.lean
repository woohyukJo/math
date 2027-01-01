import Classification.General.RadixRingSmall

/-! The successor of the largest low representative must be small. Consequently the modulus has only two small summands after one power of two is removed. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t R f z d w q r g J N M L i' s : Nat}

variable {c : Orbit b} {V : Nat → Nat}

variable {G : Nat → Nat}

namespace Prices
variable (price : Prices c L G)
include price

theorem near : 1≤b-1-2*L ∧ (b-1-2*L)+c.seed≤4 := by
  have l := price.low.2
  have cap := price.seed_small
  have hprev := c.previous
  have eq : c.atIndex (c.len-1+1)=c.seed := by
    rw [Nat.sub_add_cancel c.period.pos]
    simpa using (c.add_len 0).trans c.zero
  have paid := price.small (i:=c.len-1) (by omega) hprev
  omega

theorem multiple (arc : Arc c L y d) : 2≤d := by
  obtain ⟨i,h,l,rfl⟩ := arc
  have := price.near
  have := price.base
  have := c.pos
  have := h.pos
  have := h.left
  have := h.right
  have := c.step i
  by_cases one : d=1
  · subst d;omega
  omega

theorem successor (arc : Arc c L y d) : y≤3 := by
  have d2 := price.multiple arc
  have hb := price.base
  have near := price.near
  have := c.pos
  apply Nat.le_of_not_gt
  intro large
  have alone := price.isolated arc d2 large
  have slope := price.slope_arc arc d2 large
  have fit := price.max arc.facts.2.1
  have ne : y≠L := by intro e;subst y;exact price.not_single arc
  have low := arc.facts.2.1.2
  obtain ⟨x,s,next⟩ := arc.facts.2.1.after
  have s2 : 2≤s := by
    obtain ⟨i,q,l,r⟩ := next
    have := q.left
    have := q.right
    have := q.pos
    have := c.step i
    by_cases one : s=1
    · subst s;omega
    omega
  have run := fun s => next_small (b-1) d s (w:=b-1-2*L) (z:=b-1-2*y) (base:=by omega)
    (width:=arc.thin hb) (start:=by omega) (low:=by omega) (more:=by omega)
    (cap:=by omega) (eq:=arc.formula)
  by_cases tiny : x≤3
  · have eq := next.facts.2.2.2
    have := next.facts.2.1.pos
    exact run (s-1) (by omega) (by omega) (by omega) (by omega)
  have eq := next.formula
  have := price.slope_arc next s2 (by omega)
  have := next.facts.2.1.pos
  have := next.facts.2.1.2
  have ne' : x≠y := by intro e;subst x;exact price.not_single next
  exact run s (by omega) (by omega) (by omega) (by omega)

theorem decomposition :
    ∃ a w y, 7≤a ∧ 1≤w ∧ 1≤y ∧ w+y≤4 ∧ w=b-1-2*L ∧
      Low c y ∧ b-1=2^a*w+y ∧ (w=y ∨ w=1 ∧ y=3 ∨ w=3 ∧ y=1) := by
  obtain ⟨y,d,h⟩ := price.low.after
  have hb := price.base
  have fit := price.near
  have pos := h.facts.2.1.pos
  have cap := price.small_arc h (price.multiple h) (price.successor h)
  let a := d-1
  let w := b-1-2*L
  have eq : b-1=2^a*w+y := h.facts.2.2.2.symm
  have high : 7≤a := by
    apply Nat.le_of_not_gt
    intro small
    have limit := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) (by omega : a≤6))
      (by unfold w;omega : w≤3)
    have : 2^6*3=192 := by decide
    unfold w at *;omega
  have parity : b-1=2*(2^(a-1)*w)+y := by
    rw [← Nat.mul_assoc,← Nat.pow_succ',show (a-1).succ=a by omega];exact eq
  refine ⟨a,w,y,high,fit.1,pos,cap,rfl,h.facts.2.1,eq,?_⟩
  unfold w at *;omega
end Prices

end Classification.General.Radix

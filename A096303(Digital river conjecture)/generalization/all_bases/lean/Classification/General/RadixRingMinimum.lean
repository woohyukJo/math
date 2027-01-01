import Classification.General.RadixRingDrop

/-! At a shortest spacing minimize the change in the two deficits. Its predecessor has the same spacing and would give a strictly smaller change unless the two deficits coincide. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t R f z d w q r g J N M L i' s : Nat}

variable {c : Orbit b} {V : Nat → Nat}

variable {G : Nat → Nat}

def defect (b x : Nat) := b-1-2*x
def variation (b x y : Nat) :=
  (defect b x-defect b y)+(defect b y-defect b x)

theorem Arc.expansion (one : Arc c x y d) (two : Arc c y z d) :
    2^d*variation b x y=variation b y z := by
  have first := one.formula
  have second := two.formula
  unfold variation defect
  rw [Nat.mul_add,Nat.mul_sub (2^d) (b-1-2*x),Nat.mul_sub (2^d) (b-1-2*y),first,second];omega

theorem Arc.drop (price : Prices c L G) (one : Arc c x y d) (two : Arc c y z s)
    (prev : Arc c w x t) (long : s≤t) (low : 2≤s) (large : 3<y) : s≤d → d=s := by
  intro le
  apply Nat.le_antisymm _ le
  apply Nat.le_of_not_gt
  intro desc
  have hb := price.base
  have f := one.facts.1.2
  have g := one.facts.2.1.2
  have pos := one.facts.2.1.pos
  have h := two.facts.2.1.2
  have := two.formula
  have slope := price.slope_arc one (by omega) large
  apply short_drop (b-1) (b-1-2*x) (b-1-2*y) d s (by omega) (by omega)
    (by omega) one.formula (by omega) low desc (by omega)
  rw [← prev.formula]
  exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow _ long) _

namespace Prices
variable (price : Prices c L G)
include price

theorem seed_small : c.seed≤3 := by
  apply Nat.le_of_not_gt
  intro large
  have all : ∀ x, Low c x → 3<x := by
    rintro _ ⟨⟨j,rfl⟩,_⟩;exact Nat.lt_of_lt_of_le large (c.min _)
  obtain ⟨p,q,prior⟩ := c.low.before
  have q2 : 2≤q := by
    obtain ⟨i,h,rfl,eq⟩ := prior
    have := c.min i
    have := c.pos
    have := h.pos
    have := h.left
    have step := c.step i
    by_cases one : q=1
    · subst q;omega
    omega
  have dense := price.isolated prior q2 large
  have sizes {x y d : Nat} (arc : Arc c x y d) : 2≤d := by
    obtain ⟨i,h,rfl,rfl⟩ := arc
    have := c.min i
    have := h.pos
    have := h.left
    have := h.right
    have := c.step i
    by_cases one : d=1
    · subst d;omega
    omega
  obtain ⟨s,⟨x,y,h⟩,small⟩ := minimum (P:=fun d => ∃ x y, Arc c x y d) ⟨q,p,c.seed,prior⟩
  obtain ⟨m,⟨u,v,a,eq⟩,least⟩ := minimum (P:=fun m => ∃ u v, Arc c u v s ∧ variation b u v=m)
    ⟨_,x,y,h,rfl⟩
  obtain ⟨t,d,left⟩ := a.facts.1.before
  obtain ⟨w,r,old⟩ := left.facts.1.before
  have ds := Arc.drop price left a old (small r ⟨w,t,old⟩)
    (sizes a) (all u a.facts.1) (small d ⟨t,u,left⟩)
  subst d
  have better := least _ ⟨t,u,left,rfl⟩
  have growth := left.expansion a
  have factor := Nat.pow_le_pow_right (by decide : 0<2) (sizes a)
  rw [show 2^2=4 by rfl] at factor
  have more := Nat.mul_le_mul_right (variation b t u) factor
  have zero : variation b t u=0 := by omega
  have := left.facts.1.2
  have := left.facts.2.1.2
  unfold variation defect at zero
  have : t=u := by omega
  subst t
  exact price.not_single left
end Prices

end Classification.General.Radix

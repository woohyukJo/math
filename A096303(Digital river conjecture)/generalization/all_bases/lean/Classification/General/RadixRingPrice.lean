import Classification.General.RadixRingGap

/-! Consequences of a full circle of putative failures. Every start of a zero run above three is an isolated zero. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t R f z d w q r g J N M L i' s : Nat}

variable {c : Orbit b} {V : Nat → Nat}

variable {G : Nat → Nat}

def Support (c : Orbit b) (i g : Nat) :=
  ∃ a, g≤a ∧ a≤g+1 ∧ Inverse c i a (cutoff b)

structure Prices (c : Orbit b) (L : Nat) (G : Nat → Nat) : Prop where
  base : 257≤b
  low : Low c L
  max : ∀ {x}, Low c x → x≤L
  floor : ∀ i, 6≤G i
  top : ∀ i, G i≤L+2
  slope : ∀ i, G i≤G (i+1)+1
  support : ∀ i, Support c i (G i)

theorem Arc.thin (a : Arc c x y d) (base : 257≤b) : 16*d<b-1 := by
  obtain ⟨left,right,pos,cost⟩ := a.facts
  have := left.2
  have := right.pos
  have := Nat.le_mul_of_pos_right (2^(d-1)) (by omega : 0<b-1-2*x)
  have grow (i : Nat) (large : 15≤i) : 16*(i+1)≤2^i := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le large
    clear large
    induction j with
    | zero => decide
    | succ j ih => rw [← Nat.add_assoc,Nat.pow_succ];omega
  by_cases small : d≤15
  · omega
  have := grow (d-1) (by omega);omega

namespace Prices
variable (a : Prices c L G)
include a

theorem path (i : Nat) :
    ∃ f Z, G i≤f ∧ f≤G i+1 ∧ Walk c i f (cutoff b) Z := by
  obtain ⟨f,l,r,data⟩ := a.support i
  have := a.top i
  have := a.low.2
  have := a.floor i
  obtain ⟨Z,h⟩ := data.walk a.base (by omega) (by omega) (Nat.le_refl _)
  exact ⟨f,Z,l,r,h⟩

theorem choice (i : Nat) : c.atIndex i≤G i ∨ b-1+G i≤2*c.atIndex i+1 := by
  obtain ⟨f,_,l,r,h⟩ := a.path i
  by_cases small : c.atIndex i≤G i
  · exact .inl small
  have := h.wrap (by omega)
  omega

theorem assigned (l : 2*c.atIndex i<b-1) : c.atIndex i≤G i := by
  have := a.choice i
  have := a.floor i;omega

theorem drift (i k : Nat) : G i≤G (i+k)+k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := a.slope (i+k)
    rw [show i+k.succ=i+k+1 by omega];omega

theorem transition (large : 3<c.atIndex (i+1)) (prior : b-1<2*c.atIndex i) :
    G i≤c.atIndex (i+1)+1 := by
  have := c.step i
  have := a.choice i
  have := a.top i
  have := a.low.2
  omega

theorem small (tiny : c.atIndex (i+1)≤3) (prior : b-1<2*c.atIndex i) :
    b-1-2*L+c.atIndex (i+1)≤4 ∧ c.atIndex i≤G i := by
  have := c.step i
  have := a.choice i
  have := a.floor i
  have := a.top i
  have := a.low.2
  omega

theorem slope_arc (arc : Arc c x y d) (d2 : 2≤d) (large : 3<y) : x≤y+d := by
  obtain ⟨i,h,rfl,rfl⟩ := arc
  have l := a.assigned h.left
  have u := a.drift i (d-1)
  have high := h.high (d-1) (by omega) (by omega)
  rw [show i+d=i+(d-1)+1 by omega] at large ⊢
  have := a.transition large high
  omega

theorem small_arc (arc : Arc c x y d) (d2 : 2≤d) (tiny : y≤3) :
    b-1-2*L+y≤4 := by
  obtain ⟨i,h,rfl,rfl⟩ := arc
  have high := h.high (d-1) (by omega) (by omega)
  rw [show i+d=i+(d-1)+1 by omega] at tiny ⊢
  exact (a.small tiny high).1

theorem isolated (arc : Arc c x y d) (d2 : 2≤d) (large : 3<y) : b-1<4*y := by
  have := arc.thin a.base
  have := a.slope_arc arc d2 large
  have eq := arc.formula
  have under := arc.facts.1.2
  have low := arc.facts.2.1.2
  have bound := Nat.mul_le_mul_right (b-1-2*x)
    (Nat.pow_le_pow_right (by decide : 0<2) d2)
  rw [show 2^2=4 by rfl] at bound
  omega
end Prices

end Classification.General.Radix

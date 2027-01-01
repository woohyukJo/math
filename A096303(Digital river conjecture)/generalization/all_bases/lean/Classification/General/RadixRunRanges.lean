import Classification.General.RadixRunTest

/-! Intersect the elementary bounds on a whole rotation group. Each failed group must keep its true price inside the resulting interval. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t S E H R f z d w q r g J N M L i' s : Nat}

variable {c : Orbit b} {V : Nat → Nat}

variable {G : Nat → Nat}

namespace Run
variable {P : Nat → Prop}

structure Range where
  lo : Nat
  hi : Nat

def Inside (x : Nat) (v : Range) := v.lo≤x ∧ x≤v.hi

def narrow (D x : Nat) (v : Range) : Range :=
  if 2*x≤D+3 then ⟨max x v.lo,v.hi⟩ else ⟨v.lo,min v.hi (2*x+1-D)⟩

theorem kept {v : Range} (h : Inside g v) (small : 6≤g) (cap : 2*g≤D+3)
    (split : x≤g ∨ D+g≤2*x+1) : Inside g (narrow D x v) := by
  unfold Inside narrow at *
  split <;> dsimp <;> omega

def fold (D : Nat) (xs : Nat → Nat) (v : Range) : Nat → Range
  | 0 => v
  | n+1 => narrow D (xs n) (fold D xs v n)

def ranges (c : Orbit b) (L g i : Nat) :=
  fold (b-1) (fun k => c.atIndex (i+c.groups*k)) ⟨g,L+2⟩ c.multiplicity

namespace Chain
variable (a : Chain c L G)
include a

theorem side (test : Test c L G i) (eq : j%c.groups=i) :
    c.atIndex j≤G i ∨ b-1+G i≤2*c.atIndex j+1 := by
  obtain ⟨floor,top,support⟩ := test
  obtain ⟨f,le,cap,inv⟩ := support j eq
  have := a.low.2
  obtain ⟨Z,h⟩ := inv.walk a.base (by omega) (by omega) (Nat.le_refl _)
  by_cases small : c.atIndex j≤G i
  · exact .inl small
  have := h.wrap (by omega);omega

theorem fits (test : Test c L G i) (valid : i<c.groups) (le : g≤G i) :
    Inside (G i) (ranges c L g i) := by
  have bound (n : Nat) :
      Inside (G i) (fold (b-1) (fun k => c.atIndex (i+c.groups*k)) ⟨g,L+2⟩ n) := by
    induction n with
    | zero => exact ⟨le,test.2.1⟩
    | succ n ih =>
      have := a.low.2
      have := test.2.1
      rw [fold]
      exact kept ih test.1 (by omega)
        (a.side test (by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt valid]))
  exact bound _
end Chain
end Run

end Classification.General.Radix

import Classification.General.RadixRunLength

/-! Index a failed group by the representative tested for the inverse, one phase before its pre-hold group. Price slopes are needed only on adjacent failed groups. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t S E H R f z d w q r g J N M L i' s : Nat}

variable {c : Orbit b} {V : Nat → Nat}

variable {G : Nat → Nat}

namespace Run
variable {P : Nat → Prop}

def Test (c : Orbit b) (L : Nat) (γ : Nat → Nat) (i : Nat) :=
  6≤γ i ∧ γ i≤L+2 ∧ ∀ j, j%c.groups=i → Support c j (γ i)

structure Chain (c : Orbit b) (L : Nat) (γ : Nat → Nat) : Prop where
  base : 257≤b
  low : Low c L
  max : ∀ {x}, Low c x → x≤L
  slope : ∀ i, Test c L γ (i%c.groups) → Test c L γ ((i+1)%c.groups) →
    γ (i%c.groups)≤γ ((i+1)%c.groups)+1

def Segment (c : Orbit b) (L : Nat) (γ : Nat → Nat) (S N : Nat) :=
  ∀ k<N, Test c L γ ((S+k)%c.groups)

theorem through (pos : 0<g) (S j : Nat) :
    ∃ k<g, (S+k)%g=j%g := by
  have x := Nat.mod_lt S pos
  have y := Nat.mod_lt j pos
  by_cases l : S%g≤j%g
  · refine ⟨j%g-S%g,by omega,?_⟩
    rw [← Nat.mod_add_mod,Nat.add_sub_of_le l,Nat.mod_mod]
  refine ⟨g+j%g-S%g,by omega,?_⟩
  rw [← Nat.mod_add_mod,Nat.add_sub_of_le (by omega),Nat.add_mod_left,Nat.mod_mod]

namespace Chain
variable (a : Chain c L G)
include a

theorem no_cycle (seg : Segment c L G S N) : N<c.groups := by
  apply Nat.lt_of_not_ge;intro long
  have all (j : Nat) : Test c L G (j%c.groups) := by
    obtain ⟨k,l,e⟩ := through c.positive S j
    rw [← e];exact seg k (by omega)
  exact Prices.impossible (c:=c) (L:=L) (G:=fun i => G (i%c.groups))
    ⟨a.base,a.low,a.max,fun i => (all i).1,fun i => (all i).2.1,
     fun i => a.slope i (all i) (all (i+1)),fun i => (all i).2.2 i rfl⟩

theorem strip (seg : Segment c L G S N) :
    Strip c (fun i => G (i%c.groups)) S (S+N) := by
  have all (i : Nat) (l : S≤i) (r : i<S+N) : Test c L G (i%c.groups) := by
    have h := seg (i-S) (by omega)
    rwa [Nat.add_sub_of_le l] at h
  have low := a.low.2
  refine ⟨fun i l r => (all i l r).1,?_,?_,?_⟩
  · intro i l r
    have := (all i l r).2.1;omega
  · intro i l r
    exact a.slope i (all i l (by omega)) (all (i+1) (by omega) r)
  intro i l r
  obtain ⟨floor,top,support⟩ := all i l r
  obtain ⟨f,le,cap,inv⟩ := support i rfl
  obtain ⟨Z,h⟩ := inv.walk a.base (by omega) (by omega) (Nat.le_refl _)
  by_cases small : c.atIndex i≤G (i%c.groups)
  · exact .inl small
  have := h.wrap (by omega);omega

theorem bound (seg : Segment c L G S N) (large : b-1≤2^R) (big : 60*(R*R)<b-1) :
    N<min c.groups (threshold R) := by
  have short := a.no_cycle seg
  have := Nat.le_of_dvd c.period.pos c.divides
  have ctx : Context c (fun i => G (i%c.groups)) S (S+N) R :=
    ⟨a.base,large,big,by omega,a.strip seg⟩
  have := ctx.short;omega
end Chain
end Run

end Classification.General.Radix

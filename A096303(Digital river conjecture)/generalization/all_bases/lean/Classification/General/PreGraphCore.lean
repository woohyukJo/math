import Classification.General.PreChainSelect
import Classification.General.PreWrapCharge

/-! High records at the next price. The transfer graph is partial. Both coordinates are translated by a single leading digit before taking an edge. -/
namespace Classification.General.PreFast.FastGraph
open Matched Chain
open PreTerminal (Mark Seen Event)
variable {b h g k l i j q d n t K L U N W M lo hi u v s H w T Y : Nat}
  {allow : Int → Prop} {p A π : Int} {x y : Nat → Nat} {c a e : Mark}

theorem mark_eq (one : Event T Y lo t x c) (two : Event T Y lo s y a)
    (f : ExactPortion b A lo t x) (g' : ExactPortion b A lo s y)
    (same : x lo=y lo) : c=a := by
  have := one.time two f g' same
  have := two.time one g' f same.symm
  have eq : s=t := by omega
  subst s
  have := PreTerminal.agree f g' same one.ord (Nat.le_refl _)
  have := one.clock
  have := two.clock
  have := one.value
  have := two.value
  have := one.kind
  have := two.kind
  cases c;cases a
  simp only [Mark.mk.injEq] at *
  omega

def vertex (b h g L : Nat) (allow : Int → Prop) (c : Mark) :=
  c.lead≤b^h ∧ c.gain≤PreTerminal.entry b L h ∧ 8*c.miss≤b^(h+1) ∧
    ∃ lo t x p, x lo≤PreTerminal.entry b L h ∧ ExactPortion b (g+1:Nat) lo t x ∧
      allow p ∧ PortionPhase b (g+1:Nat) lo t x p ∧ Event (b^h) (b^(h+1)) lo t x c

theorem finite (b h g L : Nat) (allow : Int → Prop) :
    Bounded (vertex b h g L allow) := by
  let xs := (List.range (b^h+1)).flatMap fun l =>
    (List.range (PreTerminal.entry b L h+1)).flatMap fun y =>
      (List.range (b^(h+1)+1)).map fun z => Mark.mk l y z
  refine ⟨xs.length,xs,Nat.le_refl _,?_⟩
  rintro c ⟨time,high,low,_⟩
  exact List.mem_flatMap.mpr ⟨c.lead,List.mem_range.mpr (by omega),
    List.mem_flatMap.mpr ⟨c.gain,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨c.miss,List.mem_range.mpr (by omega),rfl⟩⟩⟩

def edge (b h g : Nat) (c a : Mark) :=
  ∃ t s x, Seen b h 1 x t c ∧ ExactPortion b (g+1:Nat) t s x ∧
    Event (2*b^h) (2*b^(h+1)) t s x a

theorem edge.unique (one : edge b h g c a) (two : edge b h g c e) : a=e := by
  obtain ⟨t,s,x,⟨l,u⟩,f,event⟩ := one
  obtain ⟨i,j,y,⟨r,v⟩,g',ev⟩ := two
  have eq : i=t := by omega
  subst i
  exact mark_eq event ev f g' (by omega)

def transfer (b h g L : Nat) (allow : Int → Prop) : Graph Mark where
  vertex := vertex b h g L allow
  step c a := vertex b h g L allow a ∧ edge b h g c a
  finite := finite b h g L allow
  target := fun _ step => step.1
  functional := fun _ l r => edge.unique l.2 r.2

def High (b h i lo : Nat) (x : Nat → Nat) (c : Mark) :=
  8*c.miss≤b^(h+1) ∧ ∃ t, Event (i*b^h) (i*b^(h+1)) lo t x c

def Low (b h i lo : Nat) (x : Nat → Nat) := ¬∃ c, High b h i lo x c

end Classification.General.PreFast.FastGraph

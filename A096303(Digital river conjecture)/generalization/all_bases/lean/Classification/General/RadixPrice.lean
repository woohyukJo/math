import Classification.General.RadixUpper
import Classification.General.RadixLaunch

/-! A canonical fast price at every group. It is a true first coefficient whenever passage fails. Indices refer to the inverse test, so the speed group is the successor. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t S E H R f z d w q r g J N M L i' s : Nat}

variable {c : Orbit b} {V : Nat → Nat}

variable {G : Nat → Nat}

variable {A C : Int} {Y B W T U d0 : Nat}
open FiniteEntrance

namespace Price
open LinePortion Physical.Pre

def next (c : Orbit b) (i : Nat) := (i+1)%c.groups

def Lines (c : Orbit b) (g : Nat) :=
  ∀ i<c.groups, ∀ a, Realizes b a 1 (c.Group i) → (g : Int)≤a

def First (c : Orbit b) (i f : Nat) :=
  Realizes b f 1 (c.Group i) ∧ ∀ a, Realizes b a 1 (c.Group i) → (f : Int)≤a

noncomputable def fee (c : Orbit b) (L g i : Nat) :=
  (cutPrice (fun a => Realizes b a 1 (c.Group (next c i))) ↑g ↑(L+3:Nat)).toNat

def Miss (c : Orbit b) (L g i : Nat) :=
  ¬ Fast b (fee c L g i) (c.Group (next c i))

theorem spec (speed : Lines c g) (i L : Nat) :
    g≤fee c L g i ∧ (L+3≤fee c L g i ∨ First c (next c i) (fee c L g i)) := by
  let P := fun a => Realizes b a 1 (c.Group (next c i))
  obtain ⟨low,cap,price,edge⟩ := cutPrice_spec P ↑g ↑(L+3:Nat)
  have eq : (↑(fee c L g i) : Int) = cutPrice P ↑g ↑(L+3:Nat) :=
    Int.toNat_of_nonneg (Int.le_trans (Int.ofNat_nonneg _) low)
  refine ⟨by omega,?_⟩
  rcases edge with hi|line
  · exact .inl (by omega)
  right
  unfold First
  rw [eq]
  exact ⟨line,fun a h => price a (speed _ (Nat.mod_lt _ c.positive) _ h) h⟩

theorem Miss.cap (miss : Miss c L g i) (hb : 257≤b) (top : Top c L) : fee c L g i≤L+2 :=
  top.bound (by omega) miss

theorem Miss.first (miss : Miss c L g i) (hb : 257≤b) (top : Top c L) (speed : Lines c g) :
    First c (next c i) (fee c L g i) :=
  (spec speed i L).2.resolve_left (by have := miss.cap hb top;omega)

noncomputable def marked (c : Orbit b) (L g i : Nat) : Nat := by
  classical
  exact if Miss c L g i then fee c L g i else 0

theorem Miss.mark (miss : Miss c L g i) : marked c L g i=fee c L g i := by
  unfold marked;rw [if_pos miss]

theorem missed (test : Run.Test c L (marked c L g) i) : Miss c L g i := by
  by_cases miss : Miss c L g i
  · exact miss
  have := test.1
  rw [marked,if_neg miss] at this;omega

theorem lower (speed : Lines c g) : Run.Lower c L (marked c L g) g := by
  intro i _ test
  rw [(missed test).mark]
  exact (spec speed i L).1
end Price

end Classification.General.Radix

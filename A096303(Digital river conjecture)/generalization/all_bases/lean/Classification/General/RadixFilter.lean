import Classification.General.RadixPrice
import Classification.General.RadixPassage

/-! Turn failed fast-passage tests into arithmetic obstructions. Only true misses are charged. This keeps the adjacent-price argument local to failed groups. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t S E H R f z d w r g J N M L i' s : Nat}

variable {c : Orbit b} {V : Nat → Nat}

variable {G : Nat → Nat}

variable {A C : Int} {Y B W T U d0 : Nat}
open FiniteEntrance

namespace Price
open LinePortion Physical.Pre

structure Facts (c : Orbit b) (L g : Nat) : Prop where
  base : 257≤b
  floor : 6≤g
  top : Top c L
  lines : Lines c g
  suffix : ∀ i<c.groups, Miss c L g i →
    First c (next c i) (fee c L g i) → Failed c (fee c L g i) i
  delay : ∀ i<c.groups, Miss c L g i →
    First c (next c i) (fee c L g i) → fee c L g i≤L →
    ∀ f, fee c L g i+2≤f → f≤L+2 → Fast b f (c.Group i)

namespace Facts
variable (q : Facts c L g)
include q

theorem tested (small : i<c.groups) (miss : Miss c L g i) :
    Run.Test c L (marked c L g) i := by
  have lower := Nat.le_trans q.floor (spec q.lines i L).1
  have upper := miss.cap q.base q.top
  have inv := q.suffix i small miss (miss.first q.base q.top q.lines)
  rw [← miss.mark] at lower upper inv
  exact Failed.test (G:=marked c L g) inv lower upper

theorem tests (small : i<c.groups) : Run.Test c L (marked c L g) i ↔ Miss c L g i :=
  ⟨missed,q.tested small⟩

theorem drop (left : Miss c L g i) (right : Miss c L g (next c i)) :
    fee c L g i≤fee c L g (next c i)+1 := by
  apply Nat.le_of_not_gt;intro high
  have cap := left.cap q.base q.top
  have live : next c i<c.groups := Nat.mod_lt _ c.positive
  exact left (q.delay _ live right (right.first q.base q.top q.lines)
    (by omega) _ high cap)

theorem chain : Run.Chain c L (marked c L g) := by
  refine ⟨q.base,q.top.low,q.top.max,?_⟩
  intro i one two
  have left := missed one
  have right := missed two
  rw [left.mark,right.mark]
  have eq : (i+1)%c.groups=next c (i%c.groups) := (Nat.mod_add_mod _ _ _).symm
  rw [eq] at right ⊢
  exact q.drop left right

theorem stop (enough : Run.Enough c L g N) : Run.Blocked c L (marked c L g) N :=
  q.chain.blocked (lower q.lines) enough

theorem segment :
    Run.Segment c L (marked c L g) S N ↔ ∀ t<N, Miss c L g ((S+t)%c.groups) :=
  ⟨fun seg t ht => missed (seg t ht),
   fun all t ht => q.tested (Nat.mod_lt _ c.positive) (all t ht)⟩

end Facts
end Price

end Classification.General.Radix

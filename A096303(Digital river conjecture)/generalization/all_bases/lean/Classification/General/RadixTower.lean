import Classification.General.RadixPaired
import Classification.General.PreTag
import Classification.General.PreNext

/-! On an arbitrary stable cycle a clock order at least the period is sufficient for the orbit action on both tables. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t S E H R f z d w r g J N M L i' s : Nat}

variable {c : Orbit b} {V : Nat → Nat}

variable {G : Nat → Nat}

variable {A C : Int} {Y B W T U d0 : Nat}
open FiniteEntrance

open Matched
variable {q F M' : Nat} {d p : Int} {σ : Chart.State}

variable {plan : Plan} {t' u' : Nat}
open PreTag PreTerminal LinePortion
variable {P : Mark → Prop}

theorem Orbit.tower (hb : 11≤b) : Tower c.asRow c.len := by
  refine ⟨c.data,hb,c.stable,fun {t i j} h => Radix.cancel c.period h,?_⟩
  intro k le
  rw [c.rowGroups]
  exact c.gcd (Nat.lt_of_le_of_lt le (pow_grows (Nat.le_refl 2) k))

def FullLast (c : Orbit b) (i f : Nat) :=
  ∀ j<c.len, j%c.groups=i → Often c f j

theorem full_of_row (all : Physical.Pre.LastList c.asRow (Price.next c i) f) :
    FullLast c i f := by
  intro j lt eq
  apply all j
  refine ⟨lt,?_⟩
  rw [c.rowGroups,Price.next,← eq,Nat.mod_add_mod]

theorem two_lists (hb : 128≤b) (upper : PreInner.Coarse b f)
    (lower : ∃ N, ∀ n≥N, PreNext.Lower b f (c.Group (Price.next c i)) n) :
    FullLast c i f ∨ ∃ T W N P, PreNext.Table c.asRow (Price.next c i) f T W N P := by
  rw [← c.rowGroup] at lower
  rcases PreNext.table_of_tower (Orbit.tower (c:=c) (by omega)) hb (Price.next c i)
    upper lower with first|second
  · exact .inl (full_of_row first)
  exact .inr second

end Classification.General.Radix

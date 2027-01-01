import Classification.General.RadixSlope
import Classification.General.RadixInnerRates

/-! All remaining assumptions can be supplied separately for each stable cycle. The global line bounds, both inner comparisons, and the price slope are consequences. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t S E H R f z d w r g J N M L i' s : Nat}

variable {c : Orbit b} {V : Nat → Nat}

variable {G : Nat → Nat}

variable {A C : Int} {Y B W T U d0 : Nat}
open FiniteEntrance

open Matched
variable {q F M' : Nat} {d p : Int} {σ : Chart.State}

variable {plan : Plan} {D₀ : Nat}

/-- The delay required for the inner clock is supplied by the
two rational weights and the group rates. -/
def Heights (c : Orbit b) (plan : Plan) (A : Int) (L g N e : Nat) :=
  ∀ M₀, ∃ M≥M₀, ∃ K≥PreInner.denominator b,
    ShiftControl b e K A (fun h _ => PairTest c plan A L g N M h)

structure LocalData (c : Orbit b) (plan : Plan) (A : Int) (L g N e : Nat) : Prop where
  gate : Gate c plan A N
  floor : ∀ i<c.groups, (2:Int)-↑(PreInner.slow b)≤plan.floor i
  price : Price.Estimates c L g
  run : Run.Enough c L g N ∨ Run.Blocked c L (Price.marked c L g) N
  delay : ∃ H, ∀ h≥H, Delays c plan A L g N h
  heights : Heights c plan A L g N e

theorem LocalData.rates (a : LocalData c plan A L g N e) : Inner.LocalRates c := by
  intro i hi
  obtain ⟨_,K,peak⟩ := a.gate.peaks _ hi
  refine ⟨⟨_,K,a.floor _ hi,peak⟩,?_⟩
  intro q line
  have := a.price.lines i hi q line
  have := a.price.floor;omega

theorem LocalData.criteria (a : LocalData c plan A L g N e)
    (eq : b-1=2^α*m) (odd : m%2=1) (rates : PreInner.Rates b) :
    Criteria c plan A L g N e m := by
  have facts := a.price.facts rates
  refine ⟨a.gate,facts,?_,a.delay,?_⟩
  · rcases a.run with enough|done
    · exact facts.stop enough
    exact done
  intro M₀
  obtain ⟨M,fit,K,cut,control⟩ := a.heights M₀
  obtain ⟨T,W,exit⟩ := Inner.local_exit a.price.base rates eq odd cut
  exact ⟨M,fit,.inr ⟨K,T,W,PreInner.price b,
    Nat.le_trans (PreInner.denominator_large (by have := c.base;omega)) cut,exit,control⟩⟩

def LocalInputs (b e m : Nat) :=
  ∀ c : Orbit b, c.len≤m → ∃ plan A L g N, LocalData c plan A L g N e

theorem LocalInputs.classify (s : LocalInputs b e m) (base : 257≤b)
    (eq : b-1=2^α*m) (odd : m%2=1) : ExactCycles b m e := by
  have rates : PreInner.Rates b := by
    apply Inner.rates (by omega) eq odd
    intro c fit
    obtain ⟨_,_,_,_,_,a⟩ := s c fit
    exact a.rates
  apply ComparisonInputs.classify _ base eq odd
  intro c fit
  obtain ⟨_,_,_,_,_,a⟩ := s c fit
  exact ⟨_,_,_,_,_,a.criteria eq odd rates⟩

end Classification.General.Radix

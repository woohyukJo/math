import Classification.OctalSides
import Classification.Quartic.Certified
import Classification.OctalFifthLow

namespace Classification.Octal.GateBound
open Clock

def FifthAlternative (h u : Nat) :=
  (∀ r w, Run O h 5 u (2*8^(h-1)) r w → w≤((Fifth.entry h : Nat):Int)) ∨
  ∃ i, 2*8^(h-1)≤i ∧ i<8^h ∧ RepeatAt h 5 u i

def FifthLaw := ∃ L, ∀ s : Scale second, L≤s.l →
    ∀ u, Entry s 1 3 u → FifthAlternative s.h u

theorem sideOne (law : FifthLaw) : SideOne := by
  obtain ⟨L,g⟩ := law
  obtain ⟨T,b⟩ := eventually
  refine ⟨L+T+O.b^O.B+80,?_⟩
  intro s level
  have := scaleSize s
  refine ⟨Quartic.delay (by omega),?_⟩
  intro u v input t
  have ctx : Scene s.h 2 3 u :=
    ⟨.inr rfl,by decide,by omega,⟨by omega,by decide,input.1⟩,input,b _ (by omega)⟩
  obtain ⟨n,hit⟩ := t.1
  have d := Fifth.lowBranch Quartic.certified (by omega : 80≤s.h)
  rcases g s (by omega) u input with low | rep
  · exact fifthOutput ctx (by omega) hit d low
  · exact fifthRepeat ctx (by omega) hit d rep

theorem fromRemaining (one : FifthLaw) (three : SideThree) (e : Nat) : ExactCycles 8 7 e :=
  fromSides (sideOne one) three e

end Classification.Octal.GateBound

import Classification.Decimal.Grid.Route

namespace Classification.Decimal
open GateBound

theorem lastThree : ∃ L, ∀ s : Scale, L≤s.l → ∀ u, Entry s 2 u → FourInput s.h u →
    Gate.Chain D s.h 2 s.d 3 u s.target := by
  obtain ⟨A,g⟩ := lastTwo
  obtain ⟨B,neg⟩ := eventually
  obtain ⟨C,pass⟩ := fourResult
  refine ⟨A+B+C+D.b^D.B+88,?_⟩
  intro s level u input range
  have := scaleSize s
  have big : D.b^D.B≤s.h := by omega
  have ctx := context big (by omega) (neg _ (by omega)) (by decide : 1≤2 ∧ 2≤3) input
  obtain ⟨v,t,cross⟩ := carry (j:=1) big (by decide) input
  obtain ⟨n,p⟩ := t.1
  have arrive := pass s.h (by omega) (Grid.delayFour (by omega)) ctx range p
  rw [Gate.Chain]
  exact ⟨v,cross,g s (by omega) v t.2 arrive⟩

/-- Only a short window in coefficient five remains for the unit proof. -/
def FifthWindow := ∃ L, ∀ h≥L, ∀ u, Scene h 3 u → Quiet h 3 3 u

theorem firstTwoOfWindow (law : FifthWindow) : FirstTwo := by
  obtain ⟨A,g⟩ := law
  obtain ⟨B,neg⟩ := eventually
  obtain ⟨C,pass⟩ := fourResult
  obtain ⟨D',first⟩ := quietResult
  refine ⟨A+B+C+D'+D.b^D.B+88,?_⟩
  intro s level u v w input a b
  have := scaleSize s
  have big : D.b^D.B≤s.h := by omega
  have h := context big (by omega) (neg _ (by omega)) (by decide : 1≤3 ∧ 3≤3) input
  have h' := context big (by omega) (neg _ (by omega)) (by decide : 1≤2 ∧ 2≤3) a.2
  obtain ⟨n,p⟩ := a.1
  obtain ⟨m,q⟩ := b.1
  have band := first s.h (by omega) h (.inr ⟨rfl,rfl⟩) (g s.h (by omega) u h) p
  exact pass s.h (by omega) (Grid.delayFour (by omega)) h' (fromFiveBand (by omega) band) q

theorem fromFifth (law : FifthWindow) {e : Nat} (other : OneLabel 10 e 9 decLabel 3) :
    ExactCycles 10 9 e :=
  fromTwo (firstTwoOfWindow law) other

end Classification.Decimal

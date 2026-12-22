import Classification.OctalCascade

namespace Classification.Octal
open Envelope

/-- A fixed entry tolerance now suffices, independently of the
    polynomial exponents in the preceding comparisons. -/
def EntryLaw (p : Data) (c : Nat) :=
  ∃ L, ∀ s : Scale p, L≤s.l → Earlier s c (8^(s.h-8))

theorem scaleSize {p : Data} (s : Scale p) : s.l≤s.h := by
  have e : 0<s.W := by rw [s.width];have : 0<8^s.l := O.pow_pos _;omega
  have : 8^s.l≤s.W := by rw [s.width];omega
  have := s.room
  by_cases low : s.h≤s.l
  · have : 8^s.h≤8^s.l := O.pow_mono low;omega
  omega

theorem tasksOfLaws {p : Data} {c : Nat} (base : p.a=1 ∧ c=3 ∨ p.a=2 ∧ c=1)
    (wait : DelayLaw p.a) (early : EntryLaw p c) : UpperTasks p c := by
  obtain ⟨L,g⟩ := early
  refine ⟨L+40,?_⟩
  intro s hl
  have := scaleSize s
  have big : 40≤s.h := by omega
  refine ⟨8^(s.h-8),big,?_,?_,g s (by omega),?_⟩
  · have := growth (s.h-8) (by omega);omega
  · exact O.powStrict (by omega : s.h-8<s.h)
  exact upper (by omega) wait (by omega) (Nat.le_refl _) (by split <;> omega)

theorem fromLaws (delay1 : DelayLaw 1) (delay2 : DelayLaw 2)
    (one : EntryLaw second 1) (three : EntryLaw first 3) (e : Nat) :
    ExactCycles 8 7 e :=
  fromUpper (tasksOfLaws (.inr ⟨rfl,rfl⟩) delay2 one)
    (tasksOfLaws (.inl ⟨rfl,rfl⟩) delay1 three) e

end Classification.Octal

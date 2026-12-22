import Classification.Six.Signed.Reduction
import Classification.Six.Signed.Scales

namespace Classification

/-- Two disjoint rivers represented by positive starts cover every
    permitted start, including zero when the drift is positive. -/
def ExactlyTwo (b e : Nat) := ∃ x y, 0<x ∧ 0<y ∧ ¬Meet b e x y ∧
  ∀ z, Permitted e z → Meet b e z x ∨ Meet b e z y

theorem Six.meeting : Six.Sort.LocalMeeting :=
  Six.Fast.localMeeting (Six.Signed.join Six.Signed.closingLaw)

theorem senaryCycles (e : Nat) : ExactCycles 6 5 e :=
  Six.Sort.cycles Six.meeting e

theorem senaryIff {e x y : Nat} (hx : Permitted e x) (hy : Permitted e y) :
    Meet 6 e x y ↔ (5 ∣ x+e ↔ 5 ∣ y+e) :=
  Six.Signed.criterion Six.Signed.closingLaw hx hy

theorem senaryCount (e : Nat) : ExactlyTwo 6 e := by
  obtain ⟨x,hx,a⟩ := labelWitness (m:=5) e 0 (by decide)
  obtain ⟨y,hy,b⟩ := labelWitness (m:=5) e 1 (by decide)
  refine ⟨x,y,hx,hy,?_,?_⟩
  · rw [senaryIff (.inr hx) (.inr hy)];omega
  intro z hz
  rw [senaryIff hz (.inr hx),senaryIff hz (.inr hy)]
  omega

end Classification

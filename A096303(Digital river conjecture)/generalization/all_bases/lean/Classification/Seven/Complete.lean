import Classification.Seven.Rows.Feeds
import Classification.Six.Complete

namespace Classification

theorem septenaryCycles (e : Nat) : ExactCycles 7 3 e :=
  Seven.cycles Seven.Rows.transfers e

theorem septenaryIff {e x y : Nat} (hx : Permitted e x) (hy : Permitted e y) :
    Meet 7 e x y ↔ (3 ∣ x+e ↔ 3 ∣ y+e) :=
  Seven.criterion Seven.Rows.transfers hx hy

theorem septenaryCount (e : Nat) : ExactlyTwo 7 e := by
  obtain ⟨x,hx,a⟩ := labelWitness (m:=3) e 0 (by decide)
  obtain ⟨y,hy,b⟩ := labelWitness (m:=3) e 1 (by decide)
  refine ⟨x,y,hx,hy,?_,?_⟩
  · rw [septenaryIff (.inr hx) (.inr hy)];omega
  intro z hz
  rw [septenaryIff hz (.inr hx),septenaryIff hz (.inr hy)]
  omega

end Classification

import Classification.General.WideExit
import Classification.General.UnitWitness

/-! One loss per order suffices. Its phase can vary inside the group. -/
namespace Classification.General.Physical.Post

open GroupTiming Launch OrderedCharge.Batch Matched

variable {r : Obstruction.Row} {D : Requests.Data} {b α m e x y : Nat}

def WideLosses (r : Obstruction.Row) (D : Requests.Data) : Prop :=
  ∀ i < r.groups, needed r i = true → postWidth D (next r i) = 3 →
    UnitTurn.Losses r (D.C-1) (next r i)

theorem WideLosses.units (loss : WideLosses r D) (mem : (r,D) ∈ rows)
    (peaks : PeakBatch.Peaks r D) (speed : Speeds r D) : WideUnits r D := by
  intro i hi use width
  have hr := row mem
  obtain ⟨_,peak⟩ := (bounds mem peaks speed).linear hr (next_lt hr i)
  rw [(wide_facts mem hi use width).2.2.2] at peak
  exact UnitTurn.exclude mem (UnitTurn.ceiling mem hi use width) peak (loss i hi use width)

theorem meet_of_losses (hb : 11 ≤ b) (upper : b ≤ 127)
    (factor : b-1=2^α*m) (odd : m%2=1) (S : ForBase b Starts)
    (loss : ForBase b WideLosses) (peaks : ForBase b PeakBatch.Peaks)
    (speed : ForBase b Speeds) (hx : Permitted e x) (hy : Permitted e y) :
    Meet b e x y ↔ ∃ n, (x+e)%m = 2^n*(y+e)%m := by
  apply meet_of_units hb upper factor odd S _ peaks speed hx hy
  intro r D mem eq
  exact (loss r D mem eq).units mem (peaks r D mem eq) (speed r D mem eq)

end Classification.General.Physical.Post

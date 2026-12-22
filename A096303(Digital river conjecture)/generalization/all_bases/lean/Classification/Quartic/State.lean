import Classification.Quartic.Step
import Classification.Quartic.Weight
namespace Classification.Octal.Quartic
def side (h i x A : Nat) := if x/4096=A then 5000*wt h i else 0

noncomputable def skip (h _i x y A : Nat) :=
  if x<4096*A ∧ 4096*(A+1)≤y then goal*mass h A else 0

/-- The cell is either not yet reached, already paid, or currently
    being traversed with the required local budget. -/
def State (h A i x p : Nat) :=
  x<4096*A ∨ goal*wt h A≤p ∨
    (x<4096*(A+1) ∧ Live A i (x-4096*A) (wt h A) p)

variable {h A b i x y p : Nat}

theorem growLive (g : Live A i x b p) (le : p≤y) : Live A i x b y := by
  rcases g with done|⟨low,fee⟩|high|⟨v,u,h,t,r⟩
  · exact .inl (by omega)
  · exact .inr (.inl ⟨low,by omega⟩)
  · exact .inr (.inr (.inl high))
  exact .inr (.inr (.inr ⟨v,u,h,by omega,r⟩))

theorem sideEq (h i : Nat) (loc : x/4096=A) : side h i x A=5000*wt h i := by
  rw [side,if_pos loc]

theorem update (data : DataOK) (g : Cell.Good A)
    (hi : O.s i≤7*h) (hA : O.s A≤7*h)
    (old : State h A i x p)
    (t : y+O.s i≤x+O.s x+4)
    (q : Envelope.phase 4 0 (i+1) y=2*Envelope.phase 4 0 i x%7)
    (tag : Envelope.Tagged 2 4 0 (i+1) y) :
    State h A (i+1) y (p+side h i x A+side h i y A+skip h i x y A) := by
  by_cases left : y<4096*A
  · exact .inl left
  right
  by_cases entry : x<4096*A
  · by_cases over : 4096*(A+1)≤y
    · left;rw [skip,if_pos ⟨entry,over⟩,goodMass g];omega
    rw [sideEq h i (by omega : y/4096=A)]
    have := g x entry
    have valid : Envelope.Tagged 2 4 0 (i+1) (4096*A+(y-4096*A)) := by
      rw [Nat.add_sub_of_le (Nat.le_of_not_lt left)];exact tag
    refine .inr ⟨by omega,growLive (entrance data hi hA (p:=p) (by omega) (by omega) valid) (by omega)⟩
  rcases old with l|done|⟨small,live⟩
  · omega
  · exact .inl (by omega)
  rw [sideEq h i (by omega : x/4096=A)]
  obtain ⟨s,e⟩ := offset t q (Nat.le_of_not_lt entry) small (Nat.le_of_not_lt left)
  have tr : Envelope.Tagged 2 4 0 (i+1) (4096*A+(y-4096*A)) := by
    rw [Nat.add_sub_of_le (Nat.le_of_not_lt left)]
    exact tag
  rcases through data hi hA live (by omega) s e tr with paid|⟨lim,next⟩
  · exact .inl (by omega)
  rw [sideEq h i (by omega : y/4096=A)]
  exact .inr ⟨by omega,growLive next (by omega)⟩

end Classification.Octal.Quartic

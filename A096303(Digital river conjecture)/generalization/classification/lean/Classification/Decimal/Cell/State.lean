import Classification.Decimal.Cell.Step
import Classification.Decimal.Cell.Weight
namespace Classification.Decimal.Cell
def side (h c i x A : Nat) := if x/10000=A then 5000*clk h c i else 0

noncomputable def skip (h c _i x y A : Nat) :=
  if x<10000*A ∧ 10000*(A+1)≤y then goal*(8^(5-c)*mass h A) else 0

/-- The cell is either not yet reached, already paid, or currently
    being traversed with the required local budget. -/
def State (h c A i x p : Nat) :=
  x<10000*A ∨ goal*unit h c A≤p ∨
    (x<10000*(A+1) ∧ Live c A i (x-10000*A) (unit h c A) p)

variable {c h A b i x y p : Nat}

theorem growLive (g : Live c A i x b p) (le : p≤y) : Live c A i x b y := by
  rcases g with done|⟨low,fee⟩|high|⟨v,u,h,t,r⟩
  · exact .inl (by omega)
  · exact .inr (.inl ⟨low,by omega⟩)
  · exact .inr (.inr (.inl high))
  exact .inr (.inr (.inr ⟨v,u,h,by omega,r⟩))

theorem sideEq (h c i : Nat) (loc : x/10000=A) : side h c i x A=5000*clk h c i := by
  rw [side,if_pos loc]

theorem update (data : DataOK) (hc : c≤5) (g : Good A)
    (hi : D.s i≤9*h) (hA : D.s A≤9*h)
    (old : State h c A i x p)
    (t : y+D.s i≤x+D.s x+c)
    (q : Envelope.phase c 0 (i+1) y=2*Envelope.phase c 0 i x%9)
    (tag : Envelope.Tagged c 0 (i+1) y) :
    State h c A (i+1) y (p+side h c i x A+side h c i y A+skip h c i x y A) := by
  by_cases left : y<10000*A
  · exact .inl left
  right
  by_cases entry : x<10000*A
  · by_cases over : 10000*(A+1)≤y
    · left;rw [skip,if_pos ⟨entry,over⟩,goodMass g,← unit];omega
    rw [sideEq h c i (by omega : y/10000=A)]
    have := g x entry
    have valid : Envelope.Tagged c 0 (i+1) (10000*A+(y-10000*A)) := by
      rw [Nat.add_sub_of_le (Nat.le_of_not_lt left)];exact tag
    refine .inr ⟨by omega,growLive (entrance data hc hi hA (p:=p) (by omega) (by omega) valid) (by omega)⟩
  rcases old with l|done|⟨small,live⟩
  · omega
  · exact .inl (by omega)
  rw [sideEq h c i (by omega : x/10000=A)]
  obtain ⟨s,e⟩ := offset t q (Nat.le_of_not_lt entry) small (Nat.le_of_not_lt left)
  have tr : Envelope.Tagged c 0 (i+1) (10000*A+(y-10000*A)) := by
    rw [Nat.add_sub_of_le (Nat.le_of_not_lt left)]
    exact tag
  rcases through data hc hi hA live (by omega) s e tr with paid|⟨lim,next⟩
  · exact .inl (by omega)
  rw [sideEq h c i (by omega : y/10000=A)]
  exact .inr ⟨by omega,growLive next (by omega)⟩

end Classification.Decimal.Cell

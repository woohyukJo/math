import Classification.Seven.Cell.Step
import Classification.Seven.Cell.Weight
namespace Classification.Seven.Cell
def side (h c i x A : Nat) := if x/2401=A then 5000*clk h c i else 0

noncomputable def skip (h c _i x y A : Nat) :=
  if x<2401*A ∧ 2401*(A+1)≤y then goal*(8^(3-c)*mass h A) else 0

/-- The cell is either not yet reached, already paid, or currently
    being traversed with the required local budget. -/
def State (h c A i x p : Nat) :=
  x<2401*A ∨ goal*unit h c A≤p ∨
    (x<2401*(A+1) ∧ Live c A i (x-2401*A) (unit h c A) p)

variable {c h A b i x y p : Nat}

theorem growLive (g : Live c A i x b p) (le : p≤y) : Live c A i x b y := by
  rcases g with done|⟨low,fee⟩|high|⟨v,u,h,t,r⟩
  · exact .inl (by omega)
  · exact .inr (.inl ⟨low,by omega⟩)
  · exact .inr (.inr (.inl high))
  exact .inr (.inr (.inr ⟨v,u,h,by omega,r⟩))

theorem sideEq (h c i : Nat) (loc : x/2401=A) : side h c i x A=5000*clk h c i := by
  rw [side,if_pos loc]

theorem update (data : DataOK) (hc : c≤3) (g : Good A)
    (hi : R.s i≤6*h) (hA : R.s A≤6*h)
    (old : State h c A i x p)
    (t : y+R.s i≤x+R.s x+c)
    (q : phase c 0 (i+1) y=2*phase c 0 i x%6)
    (tag : Tagged c 0 (i+1) y) :
    State h c A (i+1) y (p+side h c i x A+side h c i y A+skip h c i x y A) := by
  by_cases left : y<2401*A
  · exact .inl left
  right
  by_cases entry : x<2401*A
  · by_cases over : 2401*(A+1)≤y
    · left;rw [skip,if_pos ⟨entry,over⟩,goodMass g,← unit];omega
    rw [sideEq h c i (by omega : y/2401=A)]
    have := g x entry
    have valid : Tagged c 0 (i+1) (2401*A+(y-2401*A)) := by
      rw [Nat.add_sub_of_le (Nat.le_of_not_lt left)];exact tag
    refine .inr ⟨by omega,growLive (entrance data hc hi hA (p:=p) (by omega) (by omega) valid) (by omega)⟩
  rcases old with l|done|⟨small,live⟩
  · omega
  · exact .inl (by omega)
  rw [sideEq h c i (by omega : x/2401=A)]
  obtain ⟨s,e⟩ := offset t q (Nat.le_of_not_lt entry) small (Nat.le_of_not_lt left)
  have tr : Tagged c 0 (i+1) (2401*A+(y-2401*A)) := by
    rw [Nat.add_sub_of_le (Nat.le_of_not_lt left)]
    exact tag
  rcases through data hc hi hA live (by omega) s e tr with paid|⟨lim,next⟩
  · exact .inl (by omega)
  rw [sideEq h c i (by omega : y/2401=A)]
  exact .inr ⟨by omega,growLive next (by omega)⟩

end Classification.Seven.Cell

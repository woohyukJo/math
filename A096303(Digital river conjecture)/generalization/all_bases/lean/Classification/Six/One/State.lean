import Classification.Six.One.Step
import Classification.Six.Cell.Passage
import Classification.Six.One.Route

namespace Classification.Six.One
open Cell (clk unit skip sideEq Good goodMass)

/-- The cell is either not yet reached, already paid, or currently
    being traversed with the required local budget. -/
def State (h c A i x p : Nat) :=
  x<1296*A ∨ target*unit h c A≤p ∨
    (x<1296*(A+1) ∧ Live c A i (x-1296*A) (unit h c A) p)

variable {c h A b i x y p : Nat}

theorem growLive (g : Live c A i x b p) (le : p≤y) : Live c A i x b y := by
  rcases g with done|⟨low,fee⟩|high|⟨v,u,h,t,r⟩
  · exact .inl (by omega)
  · exact .inr (.inl ⟨low,by omega⟩)
  · exact .inr (.inr (.inl high))
  exact .inr (.inr (.inr ⟨v,u,h,by omega,r⟩))

theorem update (data : DataOK) (hc : c≤4) (g : Good A)
    (hi : R.s i≤5*h) (hA : R.s A≤5*h)
    (old : State h c A i x p)
    (t : y+R.s i=x+R.s x+c)
    (tag : Mark c (i+1) y) :
    State h c A (i+1) y (p+Cell.side h c i x A+Cell.side h c i y A+skip h c i x y A) := by
  by_cases left : y<1296*A
  · exact .inl left
  right
  by_cases entry : x<1296*A
  · by_cases over : 1296*(A+1)≤y
    · left
      rw [skip,if_pos ⟨entry,over⟩,goodMass g,← unit]
      have := Nat.mul_le_mul_right (unit h c A) (show target≤Cell.goal by decide)
      omega
    rw [sideEq h c i (by omega : y/1296=A)]
    have := g x entry
    have valid : Mark c (i+1) (1296*A+(y-1296*A)) := by
      rw [Nat.add_sub_of_le (Nat.le_of_not_lt left)];exact tag
    refine .inr ⟨by omega,growLive (entrance data hc hi hA (p:=p) (by omega) (by omega) valid) (by omega)⟩
  rcases old with l|done|⟨small,live⟩
  · omega
  · exact .inl (by omega)
  rw [sideEq h c i (by omega : x/1296=A)]
  have s := offset t (Nat.le_of_not_lt entry) small (Nat.le_of_not_lt left)
  have tr : Mark c (i+1) (1296*A+(y-1296*A)) := by
    rw [Nat.add_sub_of_le (Nat.le_of_not_lt left)]
    exact tag
  rcases through data hc hi hA live (by omega) s tr with paid|⟨lim,next⟩
  · exact .inl (by omega)
  rw [sideEq h c i (by omega : y/1296=A)]
  exact .inr ⟨by omega,growLive next (by omega)⟩

end Classification.Six.One

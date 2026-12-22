import Classification.OctalCellStep
import Classification.OctalCellStart1
import Classification.OctalCellStart2
import Classification.OctalCellFull1
import Classification.OctalCellFull2
namespace Classification.Octal.Cell

theorem certified {a : Nat} (ha : a=1 ∨ a=2) : DataOK a := by
  have s : (List.range 65).all (startCheck a)=true := by
    rcases ha with rfl|rfl
    · exact start1
    exact start2
  have f : (List.range 127).all (fullCheck a)=true := by
    rcases ha with rfl|rfl
    · exact full1
    exact full2
  simp only [List.all_eq_true,List.mem_range] at s f
  exact ⟨ha,fun n hn => s n (by omega),f⟩

def Good (A : Nat) := ∀ x<4096*A, x+O.s x≤4096*A+O.s A+56

open Classical in
noncomputable def mass (h A : Nat) := if Good A then wt h A else 0

def side (h i x A : Nat) := if x/4096=A then 5000*wt h i else 0

noncomputable def skip (h _i x y A : Nat) :=
  if x<4096*A ∧ 4096*(A+1)≤y then goal*mass h A else 0

/-- The cell is either not yet reached, already paid, or currently
    being traversed with the required local budget. -/
def State (h a A i x p : Nat) :=
  x<4096*A ∨ goal*wt h A≤p ∨
    (x<4096*(A+1) ∧ Live a A i (x-4096*A) (wt h A) p)

variable {h a A b i x y p : Nat}

theorem goodMass (g : Good A) (h : Nat) : mass h A=wt h A := by
  unfold mass;rw [if_pos g]

theorem growLive (g : Live a A i x b p) (le : p≤y) : Live a A i x b y := by
  rcases g with done|⟨low,fee⟩|high|⟨v,u,h,t,r⟩
  · exact .inl (by omega)
  · exact .inr (.inl ⟨low,by omega⟩)
  · exact .inr (.inr (.inl high))
  exact .inr (.inr (.inr ⟨v,u,h,by omega,r⟩))

theorem sideEq (h i : Nat) (loc : x/4096=A) : side h i x A=5000*wt h i := by
  rw [side,if_pos loc]

theorem update (data : DataOK a) (g : Good A)
    (hi : O.s i≤7*h) (hA : O.s A≤7*h)
    (old : State h a A i x p)
    (t : y+O.s i≤x+O.s x+(a+1))
    (q : Envelope.phase (a+1) 0 (i+1) y=2*Envelope.phase (a+1) 0 i x%7)
    (tag : Envelope.Tagged a (a+1) 0 (i+1) y) :
    State h a A (i+1) y (p+side h i x A+side h i y A+skip h i x y A) := by
  by_cases left : y<4096*A
  · exact .inl left
  right
  by_cases entry : x<4096*A
  · by_cases over : 4096*(A+1)≤y
    · left;rw [skip,if_pos ⟨entry,over⟩,goodMass g];omega
    rw [sideEq h i (by omega : y/4096=A)]
    by_cases small : y-4096*A≤88
    · exact .inr ⟨by omega,smallStart data small⟩
    have := g x entry
    have := data.base
    have := expensive hA (by omega : O.s i+30≤O.s A)
    exact .inl (by omega)
  rcases old with l|done|⟨small,live⟩
  · omega
  · exact .inl (by omega)
  rw [sideEq h i (by omega : x/4096=A)]
  obtain ⟨s,e⟩ := offset t q (Nat.le_of_not_lt entry) small (Nat.le_of_not_lt left)
  have tr : Envelope.Tagged a (a+1) 0 (i+1) (4096*A+(y-4096*A)) := by
    rw [Nat.add_sub_of_le (Nat.le_of_not_lt left)]
    exact tag
  rcases through data hi hA live (by omega) s e tr with paid|⟨lim,next⟩
  · exact .inl (by omega)
  rw [sideEq h i (by omega : y/4096=A)]
  exact .inr ⟨by omega,growLive next (by omega)⟩

end Classification.Octal.Cell

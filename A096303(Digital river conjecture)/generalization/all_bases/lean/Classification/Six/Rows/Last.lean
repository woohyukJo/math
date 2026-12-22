import Classification.Six.Rows.Calm

namespace Classification.Six.Rows
open Clock

def trace (h : Nat) (w : Int) : Nat → Int
  | 0 => w
  | i+1 => trial R h 0 i (trace h w i)

/-- At coefficient zero the comparison can be written with coefficient
    one and clock cost one, preserving the phase at every step. -/
theorem last {h j : Nat} {w : Int} {f : Nat → Nat} (s : Sort.Scale h f)
    (g : State h f 0 3 0 w) (low : w.toNat≤6*h) (time : j≤6^h) :
    State h f 0 3 j (trace h w j) ∧ Walk h 0 0 w j (trace h w j) ∧
      (trace h w j).toNat≤Sort.top h := by
  have hh := s.big
  obtain ⟨room,_,small,big,_⟩ := Sort.ample s
  have fit := heightFit (h/10)
  have kind : Kind 2 1 := by unfold Kind;decide
  have bound : Bound 2 1 1 (6^h) (Sort.floor h) (Sort.top h) (Sort.floor h) :=
    longFloor kind (by omega : 2≤h/10)
    (by omega : 2*height (h/10)+1≤h) 1
  have tail : Tail h 0 2 0 j (Sort.top h) := by
    intro k t x y _ stop init tag path
    obtain ⟨a,b,_,hb,ph,q⟩ := excess (B:=0) (H:=6*h) (c':=1) (d':=1)
      (by rw [R.s_zero]) (by intro;omega) (by omega) tag path (Nat.zero_le _)
    have cap : y≤Sort.top h :=
      (bound (Nat.le_trans stop time) (Nat.le_trans hb (by omega)) ph q).1
    exact ⟨by omega,fun _ => cap⟩
  have label : Label 3 2 := by unfold Label;decide
  have go (i : Nat) (lim : i≤j) :
      State h f 0 3 i (trace h w i) ∧ Walk h 0 0 w i (trace h w i) ∧
      Active h 0 2 0 i (trace h w i) := by
    induction i with
    | zero => exact ⟨g,Walk.refl _ _ _ _,begin g label (Nat.le_refl _) low⟩
    | succ i ih =>
      obtain ⟨state,path,active⟩ := ih (by omega)
      obtain ⟨b,q,u⟩ := advanceActive s state label tail time (Nat.zero_le _) lim active
      exact ⟨b,path.trans q,u⟩
  obtain ⟨b,q,active⟩ := go j (Nat.le_refl _)
  refine ⟨b,q,?_⟩
  by_cases pos : 0≤trace h w j
  · obtain ⟨k,u,clock,init,tag,path⟩ := active pos
    exact (tail clock (Nat.le_refl _) init tag path).2 rfl
  omega

end Classification.Six.Rows

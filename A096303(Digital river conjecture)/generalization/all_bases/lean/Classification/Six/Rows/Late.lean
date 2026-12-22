import Classification.Six.Rows.Arrival
import Classification.Six.Rows.LateA
import Classification.Six.Rows.Start
import Classification.Six.Rows.Cross

namespace Classification.Six.Rows
open Clock

variable {h i x c p j y : Nat} {f : Nat → Nat} {w : Int}

/-- The coefficient-three, phase-two branch has a late reset. -/
theorem lateThird (s : Sort.Scale h f) (g : State h f 3 2 0 w) (low : w.toNat≤6*h) :
    ∃ t v : Nat, 2*6^h<9*t ∧ t<6^h ∧ v≤5*h+4 ∧
      State h f 3 4 t v ∧ Walk h 3 0 w t v := by
  have hh := s.big
  obtain ⟨i,x,time,_,small,st,a⟩ := start s g low
  have tag := st.tag.tagged (by unfold Label;decide : Label 2 2) (by omega)
  rw [Int.toNat_ofNat] at tag
  have big : 300*(h-18)+600<6^(h-18) := Reverse.growth R _ (by omega)
  have large : 36≤6^h := R.pow_mono (by omega : 2≤h)
  obtain ⟨j,y,lim,hit,r⟩ := Six.exit (by unfold Mode;decide) tag
    (Nat.pow_dvd_pow 6 (by omega : 2≤h)) (by omega) (by omega)
  obtain ⟨t,v,_,lt,cap,q,b,u⟩ := cross s st lim hit r
  refine ⟨t,v,?_,by omega,cap,b,a.trans u⟩
  by_cases late : 2*6^h<9*t
  · exact late
  have := (windows (by omega : 88≤h) (by omega : x≤6^(h-18))).2.2
    (by omega : 9*(t+1)≤2*6^h+9) tag (fromPath q)
  omega

/-- A comparison from any small label-one entry in the late interval. -/
theorem firstRow (s : Sort.Scale h f) (g : State h f 3 2 0 w) (low : w.toNat≤6*h) :
    ∃ z, State h f 2 4 0 z ∧ z.toNat≤4*6^(h-1)+2*6^(h-8)+4 ∧
      R.Reaches (Sort.inner h) (point h 3 0 w) (point h 2 0 z) := by
  obtain ⟨t,v,late,lt,cap,b,u⟩ := lateThird s g low
  have hh := s.big
  have r : Tail h 3 1 t (6^h) (4*6^(h-1)+2*6^(h-8)+4) := by
    intro k j x y l h' m tag q
    exact lateA s (by omega) h' m tag q
  have lab : Label 4 1 := by unfold Label;decide
  obtain ⟨z,fresh,p,bound⟩ := continueActive s b lab r (Nat.le_refl _) (Nat.le_refl _)
    (by omega) (begin b lab (Nat.le_refl _) (by omega))
  refine ⟨z,switch s fresh (by decide),bound,?_⟩
  rw [← boundary (by decide : 0<3 ∧ 3≤4) h z]
  exact u.trans p

end Classification.Six.Rows

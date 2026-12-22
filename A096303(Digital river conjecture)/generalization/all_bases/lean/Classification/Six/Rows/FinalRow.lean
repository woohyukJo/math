import Classification.Six.Rows.Calm
import Classification.Six.Rows.Start
import Classification.Six.Rows.Cross

namespace Classification.Six.Rows

/-- Phase three already has the quiet coefficient. Phase four
    reaches the threshold and resets to phase three. -/
theorem finalRow {h p : Nat} {w : Int} {f : Nat → Nat}
    (s : Sort.Scale h f) (g : State h f 1 p 0 w) (phase : p=3 ∨ p=4)
    (low : w.toNat≤6*h) :
    ∃ z, State h f 0 3 0 z ∧ z.toNat≤6*h ∧
      R.Reaches (Sort.inner h) (point h 1 0 w) (point h 0 0 z) := by
  have finish {i : Nat} {v : Int} (state : State h f 1 3 i v)
      (walk : Walk h 1 0 w i v) (small : v.toNat≤6*h) :
      ∃ z, State h f 0 3 0 z ∧ z.toNat≤6*h ∧
        R.Reaches (Sort.inner h) (point h 1 0 w) (point h 0 0 z) := by
    obtain ⟨z,last,path,cap⟩ := calm (q:=0) s state (by unfold Label;decide : Label 3 2)
      (by omega) (by intro;intro;intro;omega) small
    refine ⟨z,switch s last (by decide),cap,?_⟩
    rw [← boundary (by decide : 0<1 ∧ 1≤4) h z]
    exact walk.trans path
  rcases phase with rfl|rfl
  · exact finish g (Walk.refl _ _ _ _) low
  have hh := s.big
  obtain ⟨i,x,time,big,_,state,walk⟩ := start s g low
  have tag := state.tag.tagged (by unfold Label;decide : Label 4 1) (by omega)
  rw [Int.toNat_ofNat] at tag
  have check : i+1≤x+1 := by
    by_cases ok : i≤x
    · omega
    have t : i=1 := by omega
    have u : x=0 := by omega
    rw [t,u] at tag
    exact False.elim ((by unfold Tagged Six.phase side;decide : ¬Tagged 1 1 0 1 0) tag)
  obtain ⟨j,y,lim,hit,r⟩ := Six.exit (by unfold Mode;decide) tag
    (Nat.pow_dvd_pow 6 (by omega : 2≤h)) state.time check
  obtain ⟨t,v,_,_,cap,_,next,tail⟩ := cross s state lim hit r
  exact finish next (walk.trans tail) (by omega)

end Classification.Six.Rows

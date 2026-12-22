import Classification.Six.Rows.Advance
import Classification.Six.Rows.Walk

namespace Classification.Six.Rows
open Clock

/-- Follow the comparison up to its first crossing. That step
    repeats the current row in the physical orbit. -/
theorem cross {h c p i x j y : Nat} {f : Nat → Nat} (s : Sort.Scale h f)
    (g : State h f c p i x) (time : j≤6^h) (hit : 6^h≤y) (r : Path c i x j y) :
    ∃ t v : Nat, i≤t ∧ t<j ∧ v≤5*h+4 ∧ Path c i x (t+1) (6^h+v) ∧
      State h f c (2*p%5) t v ∧ Walk h c i x t v := by
  induction r with
  | refl => have := g.top;omega
  | @step i x z j y eq rest ih =>
    have := rest.order
    have lt : i<6^h := by omega
    have trialEq : trial R h c i x=(z:Int) := by
      rw [trial,if_pos (by omega),Int.toNat_ofNat];omega
    have walk := move s g lt
    rw [trialEq] at walk
    by_cases high : 6^h≤z
    · obtain ⟨v,small,e,next⟩ := repeatRow s g lt (by rw [trialEq];omega)
      have out : z=6^h+v := by omega
      rw [out] at walk eq
      unfold Walk at walk
      rw [reset] at walk
      exact ⟨i,v,Nat.le_refl _,by omega,small,.step eq (.refl _ _),next,walk⟩
    have next := advance s g lt (by rw [trialEq];omega)
    rw [trialEq] at next
    obtain ⟨t,v,start,stop,small,path,resetState,tail⟩ := ih next time hit
    exact ⟨t,v,by omega,stop,small,.step eq path,resetState,walk.trans tail⟩

end Classification.Six.Rows

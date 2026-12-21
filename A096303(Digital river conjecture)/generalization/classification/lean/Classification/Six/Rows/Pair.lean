import Classification.Six.Rows.FirstEnd
import Classification.Six.Rows.SecondEnd
import Classification.Six.Rows.FinalRow
import Classification.Six.Rows.Fourth

namespace Classification.Six.Rows
open Clock

def Ready (h : Nat) (f : Nat → Nat) (w : Int) :=
  State h f 0 3 0 w ∧ w.toNat≤6*h

/-- The two incoming paths reach the same phase and height range
    on the final row. Their arrival times may be different. -/
theorem pair {h : Nat} {f : Nat → Nat} (s : Sort.Scale h f) :
    ∃ w z, Ready h f w ∧ Ready h f z ∧
      R.Reaches (Sort.inner h) (pos R h (6^(h-1)) 9) (point h 0 0 w) ∧
      R.Reaches (Sort.inner h) (pos R h (2*6^(h-1)+1) 11) (point h 0 0 z) := by
  obtain ⟨_,a,la,p⟩ := fromNine s
  obtain ⟨_,b,lb,q⟩ := firstRow s a la
  obtain ⟨_,c,lc,r⟩ := firstEnd s b lb
  obtain ⟨w,sw,lw,t⟩ := finalRow s c (.inl rfl) lc
  obtain ⟨_,a',la',_,p'⟩ := fromEleven s
  obtain ⟨_,b',lb',q'⟩ := secondRow s a' la'
  obtain ⟨_,c',lc',r'⟩ := secondEnd s b' lb'
  obtain ⟨z,sz,lz,t'⟩ := finalRow s c' (.inr rfl) lc'
  exact ⟨w,z,⟨sw,lw⟩,⟨sz,lz⟩,R.reachTrans p (R.reachTrans q (R.reachTrans r t)),
    R.reachTrans p' (R.reachTrans q' (R.reachTrans r' t'))⟩

end Classification.Six.Rows

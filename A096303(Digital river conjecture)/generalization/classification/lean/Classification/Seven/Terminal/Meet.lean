import Classification.Seven.Terminal.Split
import Classification.Seven.Terminal.Bounds

namespace Classification.Seven.Terminal

variable {l e u : Nat}

theorem placement (hl : 10000≤l) (large : e≤l) :
    ∃ τ, Gate.Placement R e (level l) 1 (post (level l)) τ := by
  have h := height hl
  have big : 300*level l+600<7^(level l) := Reverse.growth R _ (by omega)
  obtain ⟨lo,hi,_⟩ := separation hl
  have := postMod hl
  have := power (level l)
  refine ⟨(7^(level l)-post (level l)-6*level l)/6,?_⟩
  constructor
  · change 61≤7^(level l);omega
  · omega
  · omega
  change post (level l)+6*_+6*level l+1=7^(level l)+1
  omega

theorem meet (hl : 10000≤l) (small : Range (level l) u) (label : ¬3 ∣ u) :
    Gate.Chain R (level l) 1 (post (level l)) 1 u (left (level l)) := by
  have := height hl
  have big : 300*level l+600<7^(level l) := Reverse.growth R _ (by omega)
  have higher : 7^(level l)≤7^(level l+level l) := R.pow_mono (by omega : level l≤level l+level l)
  obtain ⟨lo,_,size,_⟩ := separation hl
  have out : left (level l)<R.b^(level l+level l) := by change _<7^(level l+level l);omega
  rw [Gate.Chain]
  rcases splitExit (by omega) small label with a|b
  · exact ⟨_,a,R.reachRefl _ _,out⟩
  refine ⟨_,b,⟨1,?_⟩,out⟩
  change right (level l)+R.s (right (level l))+post (level l)=left (level l)
  unfold post at *
  omega

end Classification.Seven.Terminal

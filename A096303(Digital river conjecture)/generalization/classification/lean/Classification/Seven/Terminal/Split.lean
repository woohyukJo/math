import Classification.Seven.Terminal.Entry
import Classification.Seven.Terminal.Finish
import Classification.Seven.Transport

namespace Classification.Seven.Terminal
open Clock

variable {h u : Nat}

theorem splitExit (hh : 10000≤h) (small : Range h u) (label : ¬3 ∣ u) :
    Across h 1 u (left h) ∨ Across h 1 u (right h) := by
  obtain ⟨i,x,early,low,sz,tag,p⟩ := entry hh small label
  have big : 300*h+600<7^h := Reverse.growth R _ (by omega)
  have len : 49≤7^(h-1) := R.pow_mono (by omega : 2≤h-1)
  rcases firstPassage (by omega) (by omega) sz low tag with ⟨_,r⟩|⟨_,r⟩
  · have q := travel (by omega : 6*h+1≤7^h) r
    have b : Across h 1 (pos R h (7^h-228) ((7^h+4:Nat):Int)) (left h) :=
      endpoint (t:=228) (w:=4) (z:=22) hh (.inl ⟨rfl,rfl,rfl⟩)
    exact .inl (b.pre (R.reachTrans p q))
  have q := travel (by omega : 6*h+1≤7^h) r
  have b : Across h 1 (pos R h (7^h-186) ((7^h+8:Nat):Int)) (right h) :=
    endpoint (t:=186) (w:=8) (z:=24) hh (.inr ⟨rfl,rfl,rfl⟩)
  exact .inr (b.pre (R.reachTrans p q))

theorem labelOfAligned (hh : 10000≤h) (g : Aligned h 1 u) : ¬3 ∣ u := by
  have : 300*h+600<7^h := Reverse.growth R _ (by omega)
  have := power h
  change (u+(7^h-6*h-1))%6=2 ∨ (u+(7^h-6*h-1))%6=4 at g
  omega

end Classification.Seven.Terminal

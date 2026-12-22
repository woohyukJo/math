import Classification.Six.Rows.Calm
import Classification.Six.Rows.Cross
import Classification.Six.Rows.Start
import Classification.Six.Unit.Speed

namespace Classification.Six.Rows

/-- The speed bound places the repeat in the final sixth of the block.
    The remaining clock prefixes then prevent any further repeat. -/
theorem secondEnd {h : Nat} {w : Int} {f : Nat → Nat} (s : Sort.Scale h f)
    (g : State h f 2 2 0 w) (low : w.toNat≤6*h) :
    ∃ z, State h f 1 4 0 z ∧ z.toNat≤6*h ∧
      R.Reaches (Sort.inner h) (point h 2 0 w) (point h 1 0 z) := by
  obtain ⟨i,x,early,large,small,first,startWalk⟩ := start s g low
  have hh := s.big
  have big : 300*h+600<6^h := Reverse.growth R h (by omega)
  have tag : Tagged 2 2 0 i x := by
    have tag := first.tag.tagged (by unfold Label;decide : Label 2 2) (by omega)
    rw [Int.toNat_ofNat] at tag
    exact tag
  have align : 36 ∣ 6^h := Nat.pow_dvd_pow 6 (by omega : 2≤h)
  obtain ⟨j,y,lim,high,path⟩ :=
    Six.exit (by unfold Mode;decide) tag align (by omega) (by omega)
  obtain ⟨t,v,_,stop,short,hit,after,walk⟩ := cross s first lim high path
  have speed := Unit.speed (.inr rfl) (by omega : 38≤h)
    (by omega : t+1≤6^h) (by omega) tag (fromPath hit)
  have late : 5*6^6*6^(h-7)≤t := by
    have eq : 6^h=6^8*6^(h-8) := by rw [← Nat.pow_add,Nat.add_sub_of_le (by omega : 8≤h)]
    have one : 6^(h-7)=6*6^(h-8) := by rw [← Nat.pow_succ',show (h-8).succ=h-7 by omega]
    omega
  have cost (q : Nat) (lo : 5*6^6≤q) (hi : q<6^7) : 2≤1-1+R.s q := by
    have := quietCut (by omega : 2*6^6+1≤q) hi
    omega
  obtain ⟨z,last,tail,smallEnd⟩ :=
    calm s after (by unfold Label;decide : Label 4 1) late cost (by rw [Int.toNat_ofNat];omega)
  refine ⟨z,switch s last (by decide),smallEnd,?_⟩
  have reach := (startWalk.trans walk).trans tail
  unfold Walk at reach
  rw [boundary (by decide : 0<2 ∧ 2≤4)] at reach
  exact reach

end Classification.Six.Rows

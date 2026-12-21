import Classification.Six.Rows.BeginFour
import Classification.Six.Rows.Cross

namespace Classification.Six.Rows
open Clock

variable {h i x j y : Nat} {w : Int} {f : Nat → Nat}

theorem fresh (s : Sort.Scale h f) (g : State h f 3 1 i w)
    (low : w.toNat≤5*h+4) : Recent h i w := by
  intro pos
  have hh := s.big
  refine ⟨i,w.toNat,by omega,?_,.refl _ _⟩
  apply Stamp.mark
  rw [Int.toNat_of_nonneg pos]
  exact g.tag

theorem raiseRecent (s : Sort.Scale h f) (g : State h f 3 1 i w)
    (lt : i<6^h) (recent : Recent h i w) :
    Recent h (i+1) (trial R h 3 i w) := by
  let z := trial R h 3 i w
  by_cases pos : 0≤w
  · intro high
    obtain ⟨k,v,low,m,p⟩ := recent pos
    have step : z.toNat+R.s i=w.toNat+R.s w.toNat+3 := by
      unfold z;rw [trial,if_pos pos] at high ⊢;omega
    exact ⟨k,v,low,m,p.trans (.step step (.refl _ _))⟩
  intro high
  have hh := s.big
  have bound : z.toNat≤6*h := by
    unfold z;rw [trial,if_neg pos]
    change (w+(5*h:Nat)+3-R.s (-1-w).toNat-R.s (i+1)).toNat≤6*h
    omega
  have sz : 300*h+600<6^h := Reverse.growth R _ (by omega)
  have state := advance s g lt (by change z<((6^h:Nat):Int);omega)
  refine ⟨i+1,z.toNat,bound,?_,.refl _ _⟩
  apply Stamp.mark
  rw [Int.toNat_of_nonneg high]
  exact state.tag

theorem recentLimit (s : Sort.Scale h f) (r : Recent h i w)
    (time : i≤6^(h-1)+6^(h-7)+1) : w<((6^h:Nat):Int) := by
  by_cases pos : 0≤w
  · obtain ⟨k,v,low,m,p⟩ := r pos
    have hh := s.big
    have : 300*(h-18)+600<6^(h-18) := Reverse.growth R _ (by omega)
    have := (windows (by omega : 88≤h) (by omega : v≤6^(h-18))).2.1 time m p
    omega
  exact Int.lt_of_lt_of_le (by omega : w<0) (Int.ofNat_nonneg _)

theorem progress {i : Nat} {w : Int} (s : Sort.Scale h f) (g : State h f 3 1 i w)
    (lo : i≤2*6^(h-2)) (recent : Recent h i w) :
    ∃ v, State h f 3 1 (2*6^(h-2)) v ∧ Walk h 3 i w (2*6^(h-2)) v ∧
      Recent h (2*6^(h-2)) v := by
  by_cases last : i=2*6^(h-2)
  · subst i;exact ⟨w,g,Walk.refl _ _ _ _,recent⟩
  have hh := s.big
  have eq : 6^(h-1)=6*6^(h-2) := by
    rw [← Nat.pow_succ',show (h-2).succ=h-1 by omega]
  have : 6^(h-1)≤6^h := R.pow_mono (Nat.sub_le _ _)
  have nonneg : 0≤6^(h-7) := Nat.zero_le _
  have b := raiseRecent s g (by omega) recent
  obtain ⟨a,t⟩ := stateStep s g (by omega) (recentLimit s b (by omega))
  obtain ⟨v,d,q,m⟩ := progress s a (by omega) b
  exact ⟨v,d,t.trans q,m⟩
termination_by 2*6^(h-2)-i
decreasing_by omega

end Classification.Six.Rows

import Classification.Seven.Rows.Retain
import Classification.Seven.Rows.Gap
import Classification.Seven.Rows.Segment

namespace Classification.Seven.Rows

variable {h i x j y E : Nat} {v : Nat → Int} {f : Nat → Nat}

private theorem lagUntil (p : Path 1 i x j y) (tag : Tagged 1 0 i x)
    (lo : i≤E) (hi : E≤j) (align : 49 ∣ E)
    (safe : ∀ k z, i≤k → k≤j → Path 1 i x k z → z<E) :
    ∃ u, Lag i x E u ∧ Track 1 0 E u j y ∧ 0<i := by
  have behind (k z : Nat) (time : k≤E) (q : Path 1 i x k z) : z<k := by
    by_cases past : z<k
    · exact past
    obtain ⟨t,w,b,top,r⟩ := Seven.exit (.inl rfl) (q.tag tag) align time (by omega)
    have := safe _ _ (Nat.le_trans q.order r.order) (by omega) (q.trans r)
    omega
  have go (k z : Nat) (r : Path 1 k z j y) :
      k≤E → Path 1 i x k z → Lag i x k z →
      ∃ u, Lag i x E u ∧ Track 1 0 E u j y := by
    clear p
    induction r with
    | refl t v =>
      intro b _ lag
      rw [show E=t by exact Nat.le_antisymm hi b]
      exact ⟨_,lag,.start⟩
    | @step k z w j y eq rest ih =>
      intro b q lag
      by_cases last : E=k
      · rw [last]
        exact ⟨_,lag,fromPath (.step eq rest)⟩
      have lt := behind k z b q
      apply ih hi safe (by omega) (q.trans (.step eq (.refl _ _))) (.step lag lt (Nat.le_of_eq eq) ?_)
      have := residue z
      have := residue k
      unfold phase;omega
  have := behind i x lo (.refl _ _)
  obtain ⟨u,a,b⟩ := go i x p lo (.refl _ _) (.start tag)
  exact ⟨u,a,b,by omega⟩

theorem split (s : Scale h f) (g : Flow h 4 v) :
    ((7^(h-2):Nat):Int)≤v (7^(h-1))+(7*h:Nat)+1 ∨
    (v (7^(h-1))).toNat≤4*7^(h-3)+7^(h-19) := by
  have hh := s.big
  have big : 300*(h-3)+600<7^(h-3) := Reverse.growth R _ (by omega)
  have size : 7^(h-2)=7*7^(h-3) := by rw [← Nat.pow_succ',show (h-3).succ=h-2 by omega]
  by_cases done : ((7^(h-2):Nat):Int)≤v (7^(h-1))+(7*h:Nat)+1
  · exact .inl done
  right
  by_cases last : ((3*7^(h-3):Nat):Int)≤v (7^(h-1))
  · have noHigh : ∀ i, 6*7^(h-2)≤i → i≤7^(h-1) → ((7^(h-2):Nat):Int)≤v i →
        ∃ j, i≤j ∧ j<7^(h-1) ∧ Repeat h 4 j (v j) := by
      intro i _ time high
      apply Classical.byContradiction
      intro none
      have t := retain (m:=h-2) s g (by decide : 1≤1 ∧ 1≤6) (by omega)
        time (by rw [show h-2+1=h-1 by omega];omega) (by rw [Nat.one_mul];exact high)
        (fun j a b p => none ⟨j,a,b,p⟩)
      rw [Nat.one_mul] at t
      omega
    obtain ⟨i,x,y,init,eq,tag,p,safe⟩ := segment g noHigh last
    have bound : y≤7^(h-3)+7^(h-19) := by
      by_cases late : 7^(h-3)≤i
      · exact gap hh late p.order (by omega) tag (fromPath p)
      obtain ⟨z,r,q,pos⟩ := lagUntil p tag (by omega : i≤4*7^(h-3)) (by omega)
        (Early.div49 _ (by omega)) safe
      obtain ⟨w,a,b,_⟩ := r.cut (by omega : i≤7^(h-3)) (by omega)
      have low := half (by omega : 4≤h-3) (by omega) a
      exact gap hh (Nat.le_refl _) (by omega) low b.tag (b.track.append q)
    omega
  have : 0<7^(h-19) := R.pow_pos _
  omega

end Classification.Seven.Rows

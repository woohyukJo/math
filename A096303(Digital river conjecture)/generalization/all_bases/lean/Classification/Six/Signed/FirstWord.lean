import Classification.Six.Signed.History
import Classification.Six.Signed.WordBound
import Classification.Six.Signed.Gap

namespace Classification.Six.Signed

/-- A final interior segment has to begin after clock zero. Its
    initial height is therefore bounded by the restart estimate. -/
private theorem endLag {k d a K e V u : Nat} {y : Nat → Int}
    (hk : 259≤k) (w : Window d a) (he : e≤1) (par : d*6^k≤K+2)
    (g : Frame K e (d*6^k) V (a*6^k) y) (time : u+d*6^k=a*6^k)
    (mid : 0≤y u ∧ y u<(d*6^k:Nat)) :
    ∃ i x v, x≤15*k ∧ Lag i x (d*6^k) v ∧ y u+(v:Int)+1=(d*6^k:Nat) := by
  have out : ¬Outside y (a*6^k) (d*6^k) (d*6^k) := by
    unfold Outside
    rw [show a*6^k-d*6^k=u by omega]
    omega
  obtain ⟨v,low,pos⟩ := previousAt out
  obtain ⟨i,x,_,hi,entry,how,path⟩ :=
    history hk w (Nat.le_refl _) g he par (Nat.zero_le _) (Nat.le_refl _) low pos
  have tag := atTag hk w (Nat.le_refl _) g hi entry
  have div : 36 ∣ d*6^k := Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 6 (by omega : 2≤k)) d
  obtain ⟨lag,later⟩ := path.lag tag div
  refine ⟨i,x,v,(how.resolve_left (by omega)).2.2,lag,?_⟩
  unfold At at pos
  rwa [show a*6^k-d*6^k=u by omega] at pos

theorem firstWord {k K e : Nat} {y : Nat → Int} (hk : 259≤k) (he : e≤1)
    (par : 5*6^k≤K+2) (g : Frame K e (5*6^k) (5*k+k/2) (11*6^k) y) :
    y (6*6^k) = -1 ∨ (3*6^(k-2):Nat) ≤ y (6*6^k)+1 := by
  have floor := g.low (6*6^k) (by omega)
  rw [show R.s (6*6^k)=1 by rw [← Nat.pow_succ'];exact R.powSum _] at floor
  by_cases neg : y (6*6^k)<0
  · exact .inl (by omega)
  right
  by_cases high : (5*6^k:Nat)≤y (6*6^k)
  · have : 6^(k-2)≤6^k := R.pow_mono (Nat.sub_le _ 2)
    omega
  obtain ⟨_,_,_,low,lag,eq⟩ := endLag hk (.inr ⟨rfl,.inr rfl⟩) he par g
    (by omega : 6*6^k+5*6^k=11*6^k) (by omega)
  have := firstGap hk low lag
  omega

set_option exponentiation.threshold 259 in
theorem seedWord {y : Nat → Int}
    (g : Frame (6^259-2) 0 (1*6^259) (6^11) (2*6^259) y) :
    y (6^259) = -1 ∨ (1*6^259:Nat)≤y (6^259)+(6^(259/10):Nat)+1 := by
  have floor := g.low (6^259) (by omega)
  rw [show R.s (6^259)=1 from R.powSum _] at floor
  by_cases neg : y (6^259)<0
  · exact .inl (by omega)
  right
  by_cases high : (1*6^259:Nat)≤y (6^259)
  · omega
  obtain ⟨_,_,_,low,lag,eq⟩ := endLag (by decide : 259≤259) (.inl ⟨rfl,rfl⟩)
    (by decide) (by decide) g (by decide : 6^259+1*6^259=2*6^259) (by omega)
  rw [Nat.one_mul] at lag
  have := gap (by decide : 5≤259) low lag
  omega

end Classification.Six.Signed

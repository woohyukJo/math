import Classification.Six.Signed.Descent
import Classification.Six.Signed.FirstWord
import Classification.Six.Signed.Delay
import Classification.Six.Signed.Checkpoint

namespace Classification.Six.Signed

/-- The second word starts with a checkpoint well short of the end.
    The last interior segment can only begin after the delay. -/
theorem secondWord {k K e : Nat} {y : Nat → Int} (hk : 259≤k)
    (par : (K=5*6^k-1 ∧ e=0) ∨ (K=5*6^k+55 ∧ e=1))
    (g : Frame K e (5*6^k) (5*k+k/2) (11*6^k) y) : Entry k 5 y := by
  have size : 300*k+600<6^k := Reverse.growth R _ (by omega)
  have he : e≤1 := by omega
  have gap := firstWord hk he (by omega) g
  obtain ⟨l,w,time,ready,below,pos⟩ := checkpoint hk par g gap
  have minY := g.low (6^k) (by omega)
  rw [show R.s (6^k)=1 from R.powSum _] at minY
  unfold Entry
  by_cases done : y (6^k) = -1
  · exact .inl done
  right
  by_cases high : (5*6^k:Nat)≤y (6^k)
  · have : 0<6^(k/10) := R.pow_pos _
    omega
  let v := ((5*6^k:Nat)-1-y (6^k):Int).toNat
  have up : v<5*6^k := by unfold v;omega
  have here : At y (6*6^k) (5*6^k) (5*6^k) v := by
    unfold At v
    rw [show 6*6^k-5*6^k=6^k by omega]
    omega
  have kind : Window 5 6 := by unfold Window;decide
  obtain ⟨i,x,lo,hi,atX,start,p⟩ := history hk kind (by omega) g he (by omega)
    (by omega : l≤5*6^k) (Nat.le_refl _) up here
  have tag := atTag hk kind (by omega) g hi atX
  have div := Half.div36 5 (by omega : 2≤k)
  have lag := (p.lag tag div).1
  rcases start with first|⟨lt,out,small⟩
  · subst i
    have le : l≤x := by unfold At at atX;omega
    obtain ⟨j,z,limit,hit,r⟩ := Six.exit (by unfold Mode;decide) tag div hi (by omega)
    have := p.safe j z r.order limit r
    omega
  have late : 6^(k/4)≤i := by
    by_cases a : i<6^(k/4)
    · exact False.elim (delay hk g time ready below pos (by omega) (by omega) out)
    omega
  have := lateWord hk small late lag
  unfold v at *
  omega

end Classification.Six.Signed

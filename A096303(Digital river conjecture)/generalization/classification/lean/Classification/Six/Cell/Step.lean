import Classification.Six.Cell.Live
import Classification.Six.Cell.Rate
namespace Classification.Six.Cell
variable {c A h i x y p : Nat}

theorem through (data : DataOK) (hc : c≤4) (hi : R.s i≤5*h) (hA : R.s A≤5*h)
    (live : Live c A i x (unit h c A) p) (hx : x<1296)
    (step : y+R.s i≤x+R.s x+R.s A+c)
    (res : (y+R.s i)%5=(2*x+R.s A+c)%5)
    (tag : Tagged 2 c 0 (i+1) (1296*A+y)) :
    goal*unit h c A≤p+5000*clk h c i ∨
      (y<1296 ∧ Live c A (i+1) y (unit h c A) (p+10000*clk h c i)) := by
  have split : R.s i=R.s (i/36)+R.s (i%36) := R.splitDigit i 2
  rcases live with paid|⟨low,lim⟩|high|⟨b,u,g,limit,current⟩
  · exact .inl (by omega)
  · have : R.s x≤20 := R.lowDigits 4 _ hx
    have le : y≤x := by omega
    have small := Nat.lt_of_le_of_lt le hx
    have bound := Nat.le_trans (Nat.mul_le_mul_right (unit h c A) (feeMono le hx)) lim
    refine .inr ⟨small,?_⟩
    by_cases e : (i+1)%36=0
    · exact restartWord data small e tag (by omega)
    exact .inr (.inl ⟨by rw [show (i+1)/36=i/36 by omega];exact low,by omega⟩)
  · have : R.s (i%36)≤10 := R.lowDigits 2 _ (by change _<36;omega)
    have enough := expensive hc hA (by omega : R.s i+24≤R.s A+c)
    exact .inl (by omega)
  have k := costIndex g
  have cost := charge hc k.1 hi hA k.2
  rw [show 36-i%36=35-i%36+1 by omega] at current
  have price : (y+45)%5=(2*x+index b (35-i%36))%5 := by omega
  rcases advance current (y:=y) (by omega) price with done|⟨small,next⟩
  · have := Nat.mul_le_mul_right (unit h c A) done
    rw [Nat.add_mul] at this
    exact .inl (by omega)
  refine .inr ⟨small,changeWord data small tag g ?_ next⟩
  rw [Nat.add_mul,Nat.mul_assoc 2];omega

theorem offset (step : y+R.s i≤x+R.s x+c)
    (ph : phase c 0 (i+1) y=2*phase c 0 i x%5)
    (low : 1296*A≤x) (lim : x<1296*(A+1)) (out : 1296*A≤y) :
    (y-1296*A)+R.s i≤(x-1296*A)+R.s (x-1296*A)+R.s A+c ∧
    (y-1296*A+R.s i)%5=(2*(x-1296*A)+R.s A+c)%5 := by
  have d : R.s (A*1296+(x-1296*A))=R.s A+R.s (x-1296*A) :=
    R.prefixSum A 4 _ (by change _<1296;omega)
  rw [Nat.mul_comm A 1296,Nat.add_sub_of_le low] at d
  have := residue A
  have := residue i
  unfold phase at ph
  omega

/-- The incoming half-price also applies to an entry at the end of a word. -/
theorem entrance (data : DataOK) (hc : c≤4) (hi : R.s i≤5*h) (hA : R.s A≤5*h)
    (bound : y+R.s i≤R.s A+40+c) (small : y<1296)
    (tag : Tagged 2 c 0 (i+1) (1296*A+y)) :
    Live c A (i+1) y (unit h c A) (p+5000*clk h c i) := by
  have split : R.s i=R.s (i/36)+R.s (i%36) := R.splitDigit i 2
  by_cases low : 35+c+R.s A<R.s (i/36)
  · have cost : fee y=0 := freeEntry (by omega)
    by_cases last : (i+1)%36=0
    · exact restartWord data small last tag (by rw [cost,Nat.zero_mul];omega)
    exact .inr (.inl ⟨by rw [show (i+1)/36=i/36 by omega];exact low,
      by rw [cost,Nat.zero_mul];omega⟩)
  by_cases high : R.s i+24≤R.s A+c
  · exact .inl (by have := expensive hc hA high;omega)
  let b := 35+c+R.s A-R.s (i/36)
  have : R.s (i%36)≤10 := R.lowDigits 2 _ (by change _<36;omega)
  have g : Match c A i b := by unfold Match b;omega
  have k := costIndex g
  have rate := charge hc k.1 hi hA k.2
  have e : (y+b+phase c 0 (i+1) (1296*A+y)+4*(36-(35-i%36))+4)%5=0 := by
    have := residue A
    have := residue (i/36)
    have := g.1
    unfold phase;omega
  apply changeWord data small tag g (u:=half (index b (35-i%36))) (by omega)
  exact starting data (by omega) g.2 (by omega) (phaseMem tag (by omega)) e (by omega)

end Classification.Six.Cell

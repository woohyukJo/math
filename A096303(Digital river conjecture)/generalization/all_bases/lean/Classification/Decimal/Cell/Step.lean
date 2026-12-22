import Classification.Decimal.Cell.Live
import Classification.Decimal.Cell.Rate
namespace Classification.Decimal.Cell
open Envelope
variable {c A h i x y p : Nat}

theorem through (data : DataOK) (hc : c≤5) (hi : D.s i≤9*h) (hA : D.s A≤9*h)
    (live : Live c A i x (unit h c A) p) (hx : x<10000)
    (step : y+D.s i≤x+D.s x+D.s A+c)
    (res : (y+D.s i)%9=(2*x+D.s A+c)%9)
    (tag : Tagged c 0 (i+1) (10000*A+y)) :
    goal*unit h c A≤p+5000*clk h c i ∨
      (y<10000 ∧ Live c A (i+1) y (unit h c A) (p+10000*clk h c i)) := by
  have split : D.s i=D.s (i/100)+D.s (i%100) := D.splitDigit i 2
  rcases live with paid|⟨low,lim⟩|high|⟨b,u,g,limit,current⟩
  · exact .inl (by omega)
  · have : D.s x≤36 := D.lowDigits 4 _ hx
    have le : y≤x := by omega
    have small := Nat.lt_of_le_of_lt le hx
    have bound := Nat.le_trans (Nat.mul_le_mul_right (unit h c A) (feeMono le hx)) lim
    refine .inr ⟨small,?_⟩
    by_cases e : (i+1)%100=0
    · exact restartWord data small e tag (by omega)
    exact .inr (.inl ⟨by rw [show (i+1)/100=i/100 by omega];exact low,by omega⟩)
  · have : D.s (i%100)≤18 := D.lowDigits 2 _ (by change _<100;omega)
    have enough := expensive hc hA (by omega : D.s i+51≤D.s A+c)
    exact .inl (by omega)
  have k := costIndex g
  have cost := charge hc k.1 hi hA k.2
  rw [show 100-i%100=99-i%100+1 by omega] at current
  have price : (y+53)%9=(2*x+index b (99-i%100))%9 := by omega
  rcases advance current (y:=y) (by omega) price with done|⟨small,next⟩
  · have := Nat.mul_le_mul_right (unit h c A) done
    rw [Nat.add_mul] at this
    exact .inl (by omega)
  refine .inr ⟨small,changeWord data small tag g ?_ next⟩
  rw [Nat.add_mul,Nat.mul_assoc 2];omega

theorem offset (step : y+D.s i≤x+D.s x+c)
    (ph : phase c 0 (i+1) y=2*phase c 0 i x%9)
    (low : 10000*A≤x) (lim : x<10000*(A+1)) (out : 10000*A≤y) :
    (y-10000*A)+D.s i≤(x-10000*A)+D.s (x-10000*A)+D.s A+c ∧
    (y-10000*A+D.s i)%9=(2*(x-10000*A)+D.s A+c)%9 := by
  have d : D.s (A*10000+(x-10000*A))=D.s A+D.s (x-10000*A) :=
    D.prefixSum A 4 _ (by change _<10000;omega)
  rw [Nat.mul_comm A 10000,Nat.add_sub_of_le low] at d
  have := residue A
  have := residue i
  unfold phase at ph
  omega

/-- The incoming half-price also applies to an entry at the end of a word. -/
theorem entrance (data : DataOK) (hc : c≤5) (hi : D.s i≤9*h) (hA : D.s A≤9*h)
    (bound : y+D.s i≤D.s A+72+c) (small : y<10000)
    (tag : Tagged c 0 (i+1) (10000*A+y)) :
    Live c A (i+1) y (unit h c A) (p+5000*clk h c i) := by
  have split : D.s i=D.s (i/100)+D.s (i%100) := D.splitDigit i 2
  by_cases low : 35+c+D.s A<D.s (i/100)
  · have cost : fee y=0 := freeEntry (by omega)
    by_cases last : (i+1)%100=0
    · exact restartWord data small last tag (by rw [cost,Nat.zero_mul];omega)
    exact .inr (.inl ⟨by rw [show (i+1)/100=i/100 by omega];exact low,
      by rw [cost,Nat.zero_mul];omega⟩)
  by_cases high : D.s i+51≤D.s A+c
  · exact .inl (by have := expensive hc hA high;omega)
  let b := 35+c+D.s A-D.s (i/100)
  have : D.s (i%100)≤18 := D.lowDigits 2 _ (by change _<100;omega)
  have g : Match c A i b := by unfold Match b;omega
  have k := costIndex g
  have rate := charge hc k.1 hi hA k.2
  have e : (y+b+phase c 0 (i+1) (10000*A+y)+8*(100-(99-i%100)))%9=0 := by
    have := residue A
    have := residue (i/100)
    have := g.1
    unfold phase;omega
  apply changeWord data small tag g (u:=half (index b (99-i%100))) (by omega)
  exact starting data (by omega) g.2 (by omega) (Envelope.phases tag) e (by omega)

end Classification.Decimal.Cell

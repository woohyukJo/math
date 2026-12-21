import Classification.Cubic.Live
import Classification.Cubic.Rate
namespace Classification.Octal.Cubic
open Envelope
variable {A h i x y p : Nat}

theorem through (data : DataOK) (hi : O.s i≤7*h) (hA : O.s A≤7*h)
    (live : Live A i x (wt h A) p) (hx : x<4096)
    (step : y+O.s i=x+O.s x+O.s A+3)
    (res : (y+O.s i)%7=(2*x+O.s A+3)%7)
    (tag : Tagged 1 3 0 (i+1) (4096*A+y)) :
    goal*wt h A≤p+5000*wt h i ∨
      (y<4096 ∧ Live A (i+1) y (wt h A) (p+10000*wt h i)) := by
  have split : O.s i=O.s (i/512)+O.s (i%512) := O.splitDigit i 3
  rcases live with paid|⟨low,lim⟩|high|⟨b,u,g,limit,current⟩
  · exact .inl (by omega)
  · have : O.s x≤28 := O.lowDigits 4 _ hx
    have le : y≤x := by omega
    have small := Nat.lt_of_le_of_lt le hx
    have bound := Nat.le_trans (Nat.mul_le_mul_right (wt h A) (feeMono le hx)) lim
    refine .inr ⟨small,?_⟩
    by_cases e : (i+1)%512=0
    · exact restartWord data small e tag (by omega)
    exact .inr (.inl ⟨by rw [show (i+1)/512=i/512 by omega];exact low,by omega⟩)
  · have : O.s (i%512)≤21 := O.lowDigits 3 _ (by change _<512;omega)
    have enough := expensive hA (by omega : O.s i+43≤O.s A)
    exact .inl (by omega)
  have k := costIndex g
  have cost := charge k.1 hi hA k.2
  rw [show 512-i%512=511-i%512+1 by omega] at current
  have price : (y+48)%7=(2*x+index b (511-i%512))%7 := by omega
  rcases advance current (y:=y) (by omega) price with done|⟨small,next⟩
  · have := Nat.mul_le_mul_right (wt h A) done
    rw [Nat.add_mul] at this
    exact .inl (by omega)
  refine .inr ⟨small,changeWord data small tag g ?_ next⟩
  rw [Nat.add_mul,Nat.mul_assoc 2];omega

theorem offset (step : y+O.s i=x+O.s x+3)
    (ph : phase 3 0 (i+1) y=2*phase 3 0 i x%7)
    (low : 4096*A≤x) (lim : x<4096*(A+1)) (out : 4096*A≤y) :
    (y-4096*A)+O.s i=(x-4096*A)+O.s (x-4096*A)+O.s A+3 ∧
    (y-4096*A+O.s i)%7=(2*(x-4096*A)+O.s A+3)%7 := by
  have d : O.s (A*4096+(x-4096*A))=O.s A+O.s (x-4096*A) :=
    O.prefixSum A 4 _ (by change _<4096;omega)
  rw [Nat.mul_comm A 4096,Nat.add_sub_of_le low] at d
  have := residue A
  have := residue i
  unfold phase at ph
  omega

/-- The incoming half-price also applies to an entry at the end of a word. -/
theorem entrance (data : DataOK) (hi : O.s i≤7*h) (hA : O.s A≤7*h)
    (bound : y+O.s i≤O.s A+59) (small : y<4096)
    (tag : Tagged 1 3 0 (i+1) (4096*A+y)) :
    Live A (i+1) y (wt h A) (p+5000*wt h i) := by
  have split : O.s i=O.s (i/512)+O.s (i%512) := O.splitDigit i 3
  by_cases low : 30+O.s A<O.s (i/512)
  · have cost : fee y=0 := freeEntry (by omega)
    by_cases last : (i+1)%512=0
    · exact restartWord data small last tag (by rw [cost,Nat.zero_mul];omega)
    exact .inr (.inl ⟨by rw [show (i+1)/512=i/512 by omega];exact low,
      by rw [cost,Nat.zero_mul];omega⟩)
  by_cases high : O.s i+43≤O.s A
  · exact .inl (by have := expensive hA high;omega)
  let b := 30+O.s A-O.s (i/512)
  have : O.s (i%512)≤21 := O.lowDigits 3 _ (by change _<512;omega)
  have g : Match A i b := by unfold Match b;omega
  have k := costIndex g
  have rate := charge k.1 hi hA k.2
  have e : (y+b+phase 3 0 (i+1) (4096*A+y)+6*(512-(511-i%512)))%7=0 := by
    have := residue A
    have := residue (i/512)
    have := g.1
    unfold phase;omega
  apply changeWord data small tag g (u:=half (index b (511-i%512))) (by omega)
  exact starting data (by omega) g.2 (by omega) (members tag) e (by omega)

end Classification.Octal.Cubic

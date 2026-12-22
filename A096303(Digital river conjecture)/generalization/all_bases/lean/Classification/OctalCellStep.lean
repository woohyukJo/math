import Classification.OctalCellLive
namespace Classification.Octal.Cell
open Envelope
variable {a A h i x y p : Nat}

theorem through (data : DataOK a) (hi : O.s i≤7*h) (hA : O.s A≤7*h)
    (live : Live a A i x (wt h A) p) (hx : x<4096)
    (step : y+O.s i≤x+O.s x+O.s A+(a+1))
    (res : (y+O.s i)%7=(2*x+O.s A+(a+1))%7)
    (tag : Tagged a (a+1) 0 (i+1) (4096*A+y)) :
    goal*wt h A≤p+5000*wt h i ∨
      (y<4096 ∧ Live a A (i+1) y (wt h A) (p+10000*wt h i)) := by
  have split : O.s i=O.s (i/64)+O.s (i%64) := O.splitDigit i 2
  rcases live with paid|⟨low,lim⟩|high|⟨b,u,g,limit,current⟩
  · exact .inl (by omega)
  · have : O.s x≤28 := O.lowDigits 4 _ hx
    have le : y≤x := by omega
    have small := Nat.lt_of_le_of_lt le hx
    have bound := Nat.le_trans (Nat.mul_le_mul_right (wt h A) (feeMono data.base le hx)) lim
    refine .inr ⟨small,?_⟩
    by_cases e : (i+1)%64=0
    · exact restartWord data small e tag (by omega)
    exact .inr (.inl ⟨by rw [show (i+1)/64=i/64 by omega];exact low,by omega⟩)
  · have : O.s (i%64)≤14 := O.lowDigits 2 _ (by change _<64;omega)
    have := data.base
    have enough := expensive hA (by omega : O.s i+30≤O.s A)
    exact .inl (by omega)
  have k := costIndex g
  have cost := charge data.base k.1 hi hA k.2
  rw [show 64-i%64=63-i%64+1 by omega] at current
  have price : (y+41)%7=(2*x+index b (63-i%64))%7 := by omega
  rcases advance current (y:=y) (by omega) price with done|⟨small,next⟩
  · have := Nat.mul_le_mul_right (wt h A) done
    rw [Nat.add_mul] at this
    exact .inl (by omega)
  refine .inr ⟨small,changeWord data small tag g ?_ next⟩
  rw [Nat.add_mul,Nat.mul_assoc 2];omega

theorem offset (step : y+O.s i≤x+O.s x+(a+1))
    (ph : phase (a+1) 0 (i+1) y=2*phase (a+1) 0 i x%7)
    (low : 4096*A≤x) (lim : x<4096*(A+1)) (out : 4096*A≤y) :
    (y-4096*A)+O.s i≤(x-4096*A)+O.s (x-4096*A)+O.s A+(a+1) ∧
    (y-4096*A+O.s i)%7=(2*(x-4096*A)+O.s A+(a+1))%7 := by
  have d : O.s (A*4096+(x-4096*A))=O.s A+O.s (x-4096*A) :=
    O.prefixSum A 4 _ (by change _<4096;omega)
  rw [Nat.mul_comm A 4096,Nat.add_sub_of_le low] at d
  have := residue A
  have := residue i
  unfold phase at ph
  omega

end Classification.Octal.Cell

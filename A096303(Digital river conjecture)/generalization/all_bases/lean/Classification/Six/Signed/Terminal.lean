import Classification.Six.Signed.Complement
import Classification.Six.Rows.Pair
import Classification.Six.Rows.Last

namespace Classification.Six.Signed
open Rows

variable {h i t : Nat} {w z : Int} {f : Nat → Nat}

theorem output (eq : i+t+1=6^h) :
    run (5*h) 1 0 t (-1-trace h w i) = -1-trace h w (6^h-1) := by
  induction t generalizing i with
  | zero =>
    rw [run,show i=6^h-1 by omega]
  | succ t ih =>
    rw [run,← complement eq (by omega),← trace]
    exact ih (by omega)

theorem entry (s : Sort.Scale h f) (g : Ready h f w) :
    Input (5*h) 0 1 (-1-trace h w (6^h-1-U (5*h))) := by
  have hh := s.big
  have len : U (5*h)<6^h := R.powStrict (by omega : 5*h/10<h)
  have eq : 6^h-1-U (5*h)+U (5*h)+1=6^h := by omega
  obtain ⟨state,_,top⟩ := last s g.1 g.2 (by omega : 6^h-1-U (5*h)≤6^h)
  refine ⟨?_,phaseOne (by omega) eq state.tag⟩
  have := state.floor
  have := s.high (6^h-1-(6^h-1-U (5*h)))
  obtain ⟨a,b,c,_⟩ := Sort.ample s
  rw [W,show 5*h/25=h/5 by omega]
  omega

theorem agree (s : Sort.Scale h f) (law : Same (5*h) 1 0 1)
    (a : Ready h f w) (b : Ready h f z) :
    trace h w (6^h-1)=trace h z (6^h-1) := by
  have hh := s.big
  have len : U (5*h)<6^h := R.powStrict (by omega : 5*h/10<h)
  have eq : 6^h-1-U (5*h)+U (5*h)+1=6^h := by omega
  have r := law _ _ (entry s a) (entry s b)
  rw [output eq,output eq] at r
  omega

/-- Every possible terminal point is strictly below the end of
    the common suffix supplied by the sorting argument. -/
theorem inside (s : Sort.Scale h f) (g : State h f 0 3 (6^h-1) w) :
    point h 0 (6^h-1) w<6^(Sort.length h) := by
  have hh := s.big
  have sz : 300*h+600<6^h := Reverse.growth R _ (by omega)
  have cap := g.floor
  have := s.high (6^h-1-(6^h-1))
  have top : w<((R.b^h:Nat):Int) := g.top
  have e : (point h 0 (6^h-1) w:Int)=((5*6^h*6^h:Nat):Int)-1-w := by
    rw [point,Clock.posEq R _ top]
    change ((((4-0)*6^h+(6^h-1)+1)*6^h:Nat):Int)-1-w=_
    rw [show (4-0)*6^h+(6^h-1)+1=5*6^h by omega]
  have big : 6^h≤6^h*6^h := Nat.le_mul_of_pos_left _ (by omega)
  have wide : 6^(1+h+h)≤6^(Sort.length h) :=
    R.pow_mono (by unfold Sort.length;omega : 1+h+h≤Sort.length h)
  rw [Nat.pow_add,Nat.pow_add,Nat.pow_one,Nat.mul_assoc] at wide
  rw [Nat.mul_assoc] at e
  omega

end Classification.Six.Signed

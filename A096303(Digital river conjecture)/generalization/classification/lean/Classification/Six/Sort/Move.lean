import Classification.Six.Sort.Defs

namespace Classification.Six.Sort
open Clock

/-- Even when a negative offset crosses the last row, both the
    external prefix and the local prefix increase in digit sum by one. -/
private theorem prefixGain {c n x : Nat} (hc : 1≤c ∧ c≤2) (lim : x<2*6^n) :
    R.s ((2-c)*6^n+x)+c=R.s x+2 := by
  by_cases small : x<6^n
  · have digits : R.s ((2-c)*6^n+x)=R.s (2-c)+R.s x := R.prefixSum _ n _ small
    rw [digits,R.small _ (by change 2-c<6;omega)]
    omega
  let r := x-6^n
  have rem : r<6^n := by unfold r;omega
  have split : x=1*6^n+r := by unfold r;omega
  have next : (2-c)*6^n+x=(2-c+1)*6^n+r := by rw [Nat.succ_mul];omega
  have digits : R.s ((2-c+1)*6^n+r)=R.s (2-c+1)+R.s r := R.prefixSum _ n _ rem
  have localSum : R.s (1*6^n+r)=R.s 1+R.s r := R.prefixSum _ n _ rem
  rw [next,digits,split,localSum,R.small 1 (by decide),R.small _ (by change 2-c+1<6;omega)]
  omega

theorem walkMove {h c p i j : Nat} {w z : Int} {f : Nat → Nat}
    (s : Scale h f) (g : State h f c p i w) (lt : i<6^h)
    (a : Move R h c i w j z) : Walk h c i w j z := by
  have hc := g.coeff
  have big : 300*h+600<6^h := Reverse.growth R _ (by have := s.big;omega)
  have eq : (pos R h i w:Int)=((i+1)*6^h:Nat)-1-w := posEq R i g.top
  have low : -((6^h:Nat):Int)≤w := (g.valid s).1
  have lim : pos R h i w<2*6^(h+h) := by
    have bound : (i+1)*6^h≤6^h*6^h := Nat.mul_le_mul_right (6^h) lt
    have := Nat.le_mul_of_pos_left (6^h) (by omega : 0<6^h)
    rw [Nat.pow_add];omega
  have gain := prefixGain hc lim
  have rule := moveStep R (by change 5*h+c≤6^h;omega) a
  refine ⟨1,?_⟩
  change R.T _ (point h c i w)=point h c j z
  unfold point
  rw [← rule]
  unfold ZeroCycle.Short.Radix.T ZeroCycle.Short.Radix.F
  change _=_+(pos R h i w+R.s (pos R h i w)+(6^h-5*h-c))
  omega

private theorem nextPoint {h : Nat} {w : Int} (top : w<((6^h:Nat):Int)) :
    Clock.pos R h (6^h) w=6^(h+h)+Clock.pos R h 0 w := by
  have left : (Clock.pos R h (6^h) w:Int)=((6^h+1)*6^h:Nat)-1-w := posEq R _ top
  have right : (Clock.pos R h 0 w:Int)=((0+1)*6^h:Nat)-1-w := posEq R _ top
  rw [Nat.succ_mul] at left
  rw [show 0+1=1 from rfl,Nat.one_mul] at right
  rw [Nat.pow_add]
  omega

theorem boundaryPoint {h : Nat} {w : Int} (top : w<((6^h:Nat):Int)) :
    point h 2 (6^h) w=point h 1 0 w := by
  unfold point
  rw [nextPoint top]
  omega

theorem lastPoint {h : Nat} {w : Int} (top : w<((6^h:Nat):Int)) :
    point h 1 (6^h) w=2*6^(h+h)+Clock.pos R h 0 w := by
  unfold point
  rw [nextPoint top]
  omega

end Classification.Six.Sort

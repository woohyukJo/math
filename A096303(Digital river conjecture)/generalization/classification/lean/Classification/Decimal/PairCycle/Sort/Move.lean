import Classification.Decimal.PairCycle.Sort.Defs

namespace Classification.Decimal.PairCycle.Sort
open Clock

/-- Even when a negative offset crosses the last row, both the
    external prefix and the local prefix increase in digit sum by one. -/
private theorem prefixGain {c n x : Nat} (hc : c≤1) (lim : x<2*10^n) :
    D.s ((11-c)*10^n+x)+c=D.s x+2 := by
  by_cases small : x<10^n
  · have digits : D.s ((11-c)*10^n+x)=D.s (11-c)+D.s x := D.prefixSum _ n _ small
    rw [digits,Ascend.digit (by omega : 11-c<100)]
    unfold Ascend.sum;omega
  let r := x-10^n
  have rem : r<10^n := by unfold r;omega
  have split : x=1*10^n+r := by unfold r;omega
  have next : (11-c)*10^n+x=(11-c+1)*10^n+r := by rw [Nat.succ_mul];omega
  have digits : D.s ((11-c+1)*10^n+r)=D.s (11-c+1)+D.s r := D.prefixSum _ n _ rem
  have localSum : D.s (1*10^n+r)=D.s 1+D.s r := D.prefixSum _ n _ rem
  rw [next,digits,split,localSum,D.small 1 (by decide),Ascend.digit (by omega : 11-c+1<100)]
  unfold Ascend.sum;omega

theorem walkMove {h c p i j : Nat} {w z : Int} {f : Nat → Nat}
    (s : Scale h f) (g : State h f c p i w) (lt : i<10^h)
    (a : Move D h c i w j z) : Walk h c i w j z := by
  have hc := g.coeff
  have big : 300*h+600<10^h := Reverse.growth D _ (by have := s.big;omega)
  have eq : (pos D h i w:Int)=((i+1)*10^h:Nat)-1-w := posEq D i g.top
  have low : -((10^h:Nat):Int)≤w := (g.valid s).1
  have lim : pos D h i w<2*10^(h+h) := by
    have bound : (i+1)*10^h≤10^h*10^h := Nat.mul_le_mul_right (10^h) lt
    have := Nat.le_mul_of_pos_left (10^h) (by omega : 0<10^h)
    rw [Nat.pow_add];omega
  have gain := prefixGain hc lim
  have rule := moveStep D (by change 9*h+c≤10^h;omega) a
  refine ⟨1,?_⟩
  change D.T _ (point h c i w)=point h c j z
  unfold point
  rw [← rule]
  unfold ZeroCycle.Short.Radix.T ZeroCycle.Short.Radix.F
  change _=_+(pos D h i w+D.s (pos D h i w)+(10^h-9*h-c))
  omega

theorem boundaryPoint {h c : Nat} {w : Int} (pos : 1≤c) (top : w<((10^h:Nat):Int))
    (hc : c≤1) : point h c (10^h) w=point h (c-1) 0 w := by
  have left : (Clock.pos D h (10^h) w:Int)=((10^h+1)*10^h:Nat)-1-w := posEq D _ top
  have right : (Clock.pos D h 0 w:Int)=((0+1)*10^h:Nat)-1-w := posEq D _ top
  rw [Nat.succ_mul] at left
  rw [show 0+1=1 from rfl,Nat.one_mul] at right
  unfold point
  rw [show 11-(c-1)=11-c+1 by omega,Nat.succ_mul,Nat.pow_add]
  omega

end Classification.Decimal.PairCycle.Sort

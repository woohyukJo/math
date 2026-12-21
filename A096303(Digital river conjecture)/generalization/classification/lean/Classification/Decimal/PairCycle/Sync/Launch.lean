import Classification.Decimal.PairCycle.Sync.Word

namespace Classification.Decimal.PairCycle.Sync
open PairCycle.Sort (tick)

/-- Above T the position has prefix 9, exactly canceling the leading
    digit cost of the clock. The suffix digit sum costs at most k. -/
private theorem aboveStep {k T K e B i : Nat} {y : Nat → Int}
    (g : Word k T K e B y) (nine : T=9*10^k) (time : i≤1)
    (top : (T:Int)≤y (B-i)) :
    (T:Int)-9*k≤y (B-(i+1)) ∧ y (B-(i+1))+8*k≤y (B-i)+2 := by
  have big := g.data.big
  have size := g.data.grow
  have side := g.bounds
  have tight := g.tight nine (B-i) (by omega)
  let z := (y (B-i)).toNat-T
  have small : z≤81*k := by unfold z;omega
  have short := Speed.shortDigits (by omega : 64≤k) small
  have digits : D.s (y (B-i)).toNat=9+D.s z := by
    have sum : D.s (9*10^k+z)=D.s 9+D.s z := D.prefixSum 9 k _ (by change z<10^k;omega)
    rw [show 9*10^k+z=(y (B-i)).toNat by unfold z;omega,D.small 9 (by decide)] at sum
    exact sum
  have cost := g.cost (by omega : i<T)
  rw [if_neg (by omega : T≠10^k),D.small i (by change i<10;omega)] at cost
  have step := g.step (B-(i+1)) (by omega)
  rw [tick,Nat.add_sub_cancel,show B-(i+1)+1=B-i by omega,if_pos (by omega : 0≤y (B-i)),
    show B-(i+1)=B-1-i by omega] at step
  rw [show B-(i+1)=B-1-i by omega]
  omega

/-- The second word reaches an interior checkpoint by local clock two.
    A first entry at time two uses the accumulated decrease in the excess. -/
theorem launch {k T K e B : Nat} {y : Nat → Int} (g : Word k T K e B y)
    (typeB : T=9*10^k ∧ B=10*10^k) (nonneg : 0≤y B)
    (gap : 20*dist T (y B)+10^k≤20*T) :
    ∃ i, i≤2 ∧ inside T (y (B-i)) ∧ i+1≤dist T (y (B-i)) ∧
      20*dist T (y (B-i))+10^k≤20*T := by
  have size := g.data.grow
  have big := g.data.big
  by_cases first : y B<(T:Int)
  · have h : inside T (y (B-0)) := ⟨nonneg,first⟩
    have tag := g.tag (Nat.zero_le T) h
    refine ⟨0,by decide,h,?_,gap⟩
    rw [Tag,if_pos (by decide : 0%2=0)] at tag
    omega
  have one := aboveStep g typeB.1 (by decide : 0≤1) (by rw [Nat.sub_zero];omega)
  rw [Nat.sub_zero,show 0+1=1 by rfl] at one
  by_cases second : y (B-1)<(T:Int)
  · have h : inside T (y (B-1)) := ⟨by omega,second⟩
    have tag := g.tag (by omega : 1≤T) h
    refine ⟨1,by decide,h,?_,by unfold dist;omega⟩
    rw [Tag,if_neg (by decide : ¬1%2=0)] at tag
    omega
  have two := aboveStep g typeB.1 (by decide : 1≤1) (by omega)
  rw [show 1+1=2 by rfl] at two
  have := g.tight typeB.1 B (by omega)
  refine ⟨2,by decide,?_,?_,?_⟩
  · unfold inside;omega
  · unfold dist;omega
  unfold dist;omega

end Classification.Decimal.PairCycle.Sync

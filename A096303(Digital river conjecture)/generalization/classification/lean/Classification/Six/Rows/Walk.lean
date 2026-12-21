import Classification.Six.Rows.Defs

namespace Classification.Six.Rows
open Clock

variable {h c p i : Nat} {w : Int} {f : Nat → Nat}

/-- At the final input a negative offset charges the next clock.
    Even at that endpoint, the high digit increases without a carry. -/
private theorem prefixCost (hc : c≤4) (lim : i≤6^h) :
    R.s ((4-c)*6^h+i)+c=R.s i+4 := by
  by_cases last : i=6^h
  · have d : R.s ((4-c+1)*6^h+0)=R.s (4-c+1)+R.s 0 :=
      R.prefixSum _ h _ (R.pow_pos _)
    rw [Nat.add_zero,R.s_zero,Nat.add_zero,R.small (4-c+1) (by change 4-c+1<6;omega)] at d
    rw [last,← Nat.succ_mul,d,show R.s (6^h)=1 from R.powSum h]
    omega
  have d : R.s ((4-c)*6^h+i)=R.s (4-c)+R.s i :=
    R.prefixSum _ h _ (by change i<6^h;omega)
  rw [d,R.small (4-c) (by change 4-c<6;omega)]
  omega

theorem move (s : Sort.Scale h f) (g : State h f c p i w) (lt : i<6^h) :
    Walk h c i w (i+1) (trial R h c i w) := by
  have big : 300*h+600<6^h := Reverse.growth R _ (by have := s.big;omega)
  have fit : R.D*h+4≤R.b^h := by change 5*h+4≤6^h;omega
  have eq : trial R h 4 ((4-c)*6^h+i) w=trial R h c i w := by
    rw [trial,trial]
    split
    · have := prefixCost g.coeff (Nat.le_of_lt lt);omega
    have := prefixCost (i:=i+1) g.coeff lt
    rw [Nat.add_assoc ((4-c)*6^h) i 1]
    omega
  refine ⟨1,?_⟩
  change R.T (drift R h 4) (pos R h ((4-c)*6^h+i) w)=_
  rw [Clock.step R fit (g.valid s),eq]
  rfl

theorem boundary (hc : 0<c ∧ c≤4) (h : Nat) (w : Int) :
    point h c (6^h) w=point h (c-1) 0 w := by
  unfold point
  rw [Nat.add_zero,← Nat.succ_mul,show (4-c).succ=4-(c-1) by omega]

theorem reset {x : Nat} (h c i : Nat) :
    point h c (i+1) ((6^h+x:Nat):Int)=point h c i x := by
  unfold point
  rw [← Nat.add_assoc,← Clock.reset,show ((6^h+x:Nat):Int)-((R.b^h:Nat):Int)=(x:Int) by
    change ((6^h+x:Nat):Int)-((6^h:Nat):Int)=(x:Int);omega]

end Classification.Six.Rows

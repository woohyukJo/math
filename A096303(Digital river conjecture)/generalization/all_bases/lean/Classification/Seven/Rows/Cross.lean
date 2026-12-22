import Classification.Seven.Rows.Defs

namespace Classification.Seven.Rows
open Clock

/-- A point in the first 7h+1 positions of the next block can only
    have come from the previous block, since the drift exceeds 7h. -/
private theorem nearCross {h c u z : Nat} (start : u<7^(h+h))
    (large : 7*h<drift R h c) (low : z≤7*h)
    (walk : R.Reaches (drift R h c) u (7^(h+h)+z)) : Across h c u z := by
  obtain ⟨n,eq⟩ := walk
  cases n with
  | zero => change u=7^(h+h)+z at eq;omega
  | succ n =>
    let t := ZeroCycle.Short.Radix.iter (R.T (drift R h c)) n u
    rw [ZeroCycle.Short.Radix.iter_add _ n 1] at eq
    change R.T (drift R h c) t=7^(h+h)+z at eq
    refine ⟨t,⟨n,rfl⟩,?_,eq⟩
    change t+R.s t+drift R h c=7^(h+h)+z at eq
    change t<7^(h+h);omega

/-- On the last clock a negative distance is already past the end.
    Otherwise the advancing step crosses the boundary. -/
theorem cross {h c u : Nat} {v : Nat → Int} (g : Flow h c v) (size : u≤7^h+7*h)
    (walk : ∀ i≤7^h, R.Reaches (drift R h c) u (pos R h i (v i))) :
    ∃ z, Across h c u z ∧ (z≤7*h ∨ (z:Int)=(7^h:Nat)-1-v (7^h)) := by
  let i := 7^h-1
  let w := current h c i (v i)
  have hh := g.big
  have hc := g.coeff
  have big : 300*h+600<7^h := Reverse.growth R _ (by omega)
  have fit : 6*h+c≤7^h := by omega
  have lt : i<7^h := by unfold i;omega
  have last : i+1=7^h := by unfold i;omega
  have ok := g.valid (Nat.le_of_lt lt)
  have data : Valid R h w ∧ -1-w≤((7*h:Nat):Int) ∧
      R.Reaches (drift R h c) u (pos R h i w) := by
    by_cases hit : Repeat h c i (v i)
    · have bounds := g.reset lt hit
      have bounds' : 0≤w ∧ w<((6*h+c:Nat):Int) := bounds
      refine ⟨⟨by change -((7^h:Nat):Int)≤w;omega,by change w<((7^h:Nat):Int);omega⟩,
        by omega,R.reachTrans (walk i (Nat.le_of_lt lt)) ⟨1,?_⟩⟩
      unfold Repeat at hit
      unfold w current
      rw [if_pos hit]
      exact moveStep R fit (.repeatRow ok hit)
    unfold Repeat at hit
    unfold w current
    rw [if_neg hit]
    exact ⟨ok,g.low _ (Nat.le_of_lt lt),walk _ (Nat.le_of_lt lt)⟩
  obtain ⟨valid,low,path⟩ := data
  have point : (pos R h i w:Int)=((7^(h+h):Nat):Int)-1-w := by
    rw [posEq R i valid.2,last,Nat.pow_add];rfl
  by_cases neg : w<0
  · let z := (-1-w).toNat
    have small : z≤7*h := by unfold z;omega
    have endp : pos R h i w=7^(h+h)+z := by unfold z;omega
    have room : 2*7^h<7^(h+h) := R.double (by omega : h<h+h)
    rw [endp] at path
    exact ⟨z,nearCross (by omega) (by change 7*h<7^h-6*h-c;omega) small path,.inl small⟩
  have after : (pos R h (7^h) (v (7^h)):Int)=
      ((7^(h+h)+7^h:Nat):Int)-1-v (7^h) := by
    rw [posEq R _ (g.high _ (Nat.le_refl _)),Nat.succ_mul,Nat.pow_add];rfl
  have high := g.high (7^h) (Nat.le_refl _)
  let z := (((7^h:Nat):Int)-1-v (7^h)).toNat
  refine ⟨z,⟨_,path,by change pos R h i w<7^(h+h);omega,?_⟩,.inr (by unfold z;omega)⟩
  have next : trial R h c i w=v (7^h) := by rw [← last];exact (g.tick _ lt).symm
  rw [Clock.step R fit valid,next,last]
  change _=7^(h+h)+z
  unfold z;omega

end Classification.Seven.Rows

import Classification.Seven.Terminal.Defs

namespace Classification.Seven.Terminal
open Clock

private theorem shortSum {h x : Nat} (hh : 10000≤h) (low : x≤10*h) : R.s x≤h := by
  have grow : 300*(h/6)+600<7^(h/6) := Reverse.growth R _ (by omega)
  have : R.s x≤6*(h/6) := R.lowDigits (h/6) x (by change x<7^(h/6);omega)
  omega

/-- One physical step aligns the residue even for an odd input.
    The two initial ranges differ by one assigned row. -/
private theorem first {h u : Nat} (hh : 10000≤h) (small : Range h u) (label : ¬3 ∣ u) :
    ∃ i : Nat, ∃ w : Int, i≤1 ∧ -((2*h+1:Nat):Int)≤w ∧ w<((7^(h-4):Nat):Int) ∧
      (((i:Int)-w)%6=2 ∨ ((i:Int)-w)%6=4) ∧
      R.T (drift R h 1) u=pos R h i w := by
  have grow : 300*(h-5)+600<7^(h-5) := Reverse.growth R _ (by omega)
  have room : 7^(h-4)=7*7^(h-5) := by
    rw [← Nat.pow_succ',show (h-5).succ=h-4 by omega]
  have big : 300*h+600<7^h := Reverse.growth R _ (by omega)
  have := power h
  have := residue u
  have rule : R.T (drift R h 1) u=u+R.s u+(7^h-6*h-1) := rfl
  rcases small with left|⟨near,upper⟩
  · have := shortSum hh (by omega : u≤10*h)
    let w : Int := (6*h:Nat)-u-R.s u
    refine ⟨0,w,by decide,by unfold w;omega,by unfold w;omega,by unfold w;omega,?_⟩
    rw [rule]
    change _=(((1*7^h:Nat)-1-w:Int).toNat)
    unfold w;omega
  have bound : u+R.s u≤7^h+8*h+1 := by
    by_cases before : u<7^h
    · have : R.s u≤6*h := R.lowDigits h u before
      omega
    have d : R.s (1*7^h+(u-7^h))=R.s 1+R.s (u-7^h) :=
      R.prefixSum _ h _ (by change u-7^h<7^h;omega)
    rw [Nat.one_mul,Nat.add_sub_of_le (by omega),R.small 1 (by decide)] at d
    have := shortSum hh (by omega : u-7^h≤10*h)
    omega
  let w : Int := (7^h:Nat)+(6*h:Nat)-u-R.s u
  refine ⟨1,w,by decide,by unfold w;omega,by unfold w;omega,by unfold w;omega,?_⟩
  rw [rule]
  change _=(((2*7^h:Nat)-1-w:Int).toNat)
  unfold w;omega

theorem entry {h u : Nat} (hh : 10000≤h) (small : Range h u) (label : ¬3 ∣ u) :
    ∃ i x : Nat, i≤2 ∧ i≤x ∧ x<7^(h-4) ∧ Tagged 1 0 i x ∧
      R.Reaches (drift R h 1) u (pos R h i x) := by
  obtain ⟨i,w,time,low,top,ph,firstStep⟩ := first hh small label
  have path : R.Reaches (drift R h 1) u (pos R h i w) := ⟨1,firstStep⟩
  by_cases nonneg : 0≤w
  · refine ⟨i,w.toNat,by omega,by omega,by omega,by unfold Tagged phase;omega,?_⟩
    rw [Int.toNat_of_nonneg nonneg]
    exact path
  have big : 300*h+600<7^h := Reverse.growth R _ (by omega)
  have room : 300*(h-4)+600<7^(h-4) := Reverse.growth R _ (by omega)
  have valid : Valid R h w := by
    change -((7^h:Nat):Int)≤w ∧ w<((7^h:Nat):Int)
    omega
  let z := trial R h 1 i w
  have eq : z=w+(6*h:Nat)+1-R.s (-1-w).toNat-(i+1:Nat) := by
    unfold z
    rw [trial,if_neg nonneg,R.small (i+1) (by change _<7;omega)]
    rfl
  have := shortSum hh (by omega : (-1-w).toNat≤10*h)
  have := residue (-1-w).toNat
  refine ⟨i+1,z.toNat,by omega,by omega,by omega,by unfold Tagged phase;omega,?_⟩
  rw [Int.toNat_of_nonneg (by omega : 0≤z)]
  exact R.reachTrans path ⟨1,Clock.step R (by change 6*h+1≤7^h;omega) valid i⟩

end Classification.Seven.Terminal

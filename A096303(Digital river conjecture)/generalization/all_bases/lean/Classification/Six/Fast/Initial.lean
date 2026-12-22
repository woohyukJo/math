import Classification.Six.Sort.Result
import Classification.Six.Fast.Below

namespace Classification.Six.Fast
open Clock

/-- Each ordinary step uses only its input to validate digit separation.
    The final output is allowed to reach the threshold. -/
theorem liftBelow {h i x j y : Nat} (hh : 96≤h) (p : Below 4 (6^h) i x j y) :
    R.Reaches (Sort.inner h) (pos R h i x) (pos R h j y) := by
  have big : 300*h+600<6^h := Reverse.growth R _ (by omega)
  induction p with
  | refl => exact R.reachRefl _ _
  | @step i x z j y low eq _ ih =>
    have valid : Valid R h x := by change -((6^h:Nat):Int)≤_ ∧ _<((6^h:Nat):Int);omega
    have rule : trial R h 4 i x=(z:Int) := by
      rw [trial,if_pos (by omega),Int.toNat_ofNat];omega
    refine R.reachTrans ⟨1,?_⟩ ih
    change R.T (drift R h 4) _=_
    rw [Clock.step R (by change 5*h+4≤6^h;omega) valid,rule]

/-- The sign convention is that of the physical phase. A negative
    first comparison requires one extra step, doubling the phase. -/
theorem prepare {h u : Nat} (hh : 96≤h) (small : u≤6*(h+1))
    (tag : Sort.inA (u+Sort.inner h)) :
    ∃ i x, i≤1 ∧ x≤5*h+3 ∧ Tagged 2 4 0 i x ∧
      R.Reaches (Sort.inner h) u (pos R h i x) ∧
      ((u+Sort.inner h)%5=1 → phase 4 0 i x=(if i=0 then 2 else 4)) ∧
      ((u+Sort.inner h)%5=4 → phase 4 0 i x=(if i=0 then 3 else 1)) := by
  have big : 300*h+600<6^h := Reverse.growth R _ (by omega)
  have hu := Sort.shortDigits hh (by omega : u≤50*h)
  let w := ((5*h+3:Nat):Int)-(u:Int)-R.s u
  have entry : R.Reaches (Sort.inner h) u (pos R h 0 w) := by
    refine ⟨1,?_⟩
    change u+R.s u+(6^h-5*h-4)=(((0+1)*6^h:Nat)-1-w:Int).toNat
    unfold w;omega
  have state : ∃ i x : Nat, i≤1 ∧ x≤5*h+3 ∧
      R.Reaches (Sort.inner h) u (pos R h i x) ∧
      (i=0 ∧ (x:Int)=w ∨ i=1 ∧ w<0 ∧ (x:Int)=w+(5*h:Nat)+3-R.s (-1-w).toNat) := by
    by_cases nonneg : 0≤w
    · refine ⟨0,w.toNat,by decide,by unfold w;omega,?_,.inl ⟨rfl,Int.toNat_of_nonneg nonneg⟩⟩
      rw [Int.toNat_of_nonneg nonneg];exact entry
    have hd := Sort.shortDigits hh (by unfold w;omega : (-1-w).toNat≤50*h)
    let z := trial R h 4 0 w
    have eq : z=w+(5*h:Nat)+3-R.s (-1-w).toNat := by
      unfold z
      rw [trial,if_neg nonneg,show R.s (0+1)=1 from R.small 1 (by decide)]
      change w+(5*h:Nat)+4-R.s (-1-w).toNat-(1:Nat)=_
      omega
    have ok : Valid R h w := by
      change -((6^h:Nat):Int)≤w ∧ w<((6^h:Nat):Int)
      unfold w;omega
    have posZ : 0≤z := by unfold w at *;omega
    refine ⟨1,z.toNat,by decide,by omega,?_,.inr ⟨rfl,by omega,by omega⟩⟩
    rw [Int.toNat_of_nonneg posZ]
    exact R.reachTrans entry ⟨1,Clock.step R (a:=4) (by change 5*h+4≤6^h;omega) ok 0⟩
  obtain ⟨i,x,time,limit,hit,start⟩ := state
  have pow := power h
  have ru := residue u
  have rw' := residue (-1-w).toNat
  have a : (u+Sort.inner h)%5=1 → w%5=0 := by unfold w Sort.inner;omega
  have b : (u+Sort.inner h)%5=4 → w%5=4 := by unfold w Sort.inner;omega
  have first : (u+Sort.inner h)%5=1 → phase 4 0 i x=(if i=0 then 2 else 4) := by
    intro h1
    have := a h1
    rcases start with ⟨rfl,e⟩|⟨rfl,l,e⟩ <;> simp only [phase,ite_true,if_neg (by decide : ¬1=0)] <;> omega
  have second : (u+Sort.inner h)%5=4 → phase 4 0 i x=(if i=0 then 3 else 1) := by
    intro h4
    have := b h4
    rcases start with ⟨rfl,e⟩|⟨rfl,l,e⟩ <;> simp only [phase,ite_true,if_neg (by decide : ¬1=0)] <;> omega
  refine ⟨i,x,time,limit,?_,hit,first,second⟩
  unfold Sort.inA at tag
  unfold Tagged side
  split <;> split at first <;> split at second <;> omega

end Classification.Six.Fast

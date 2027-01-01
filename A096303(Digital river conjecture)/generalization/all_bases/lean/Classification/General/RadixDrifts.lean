import Classification.General.RadixCrossInputs

/-! For the local pair test the goal depends only on the height. A selection proof at drift zero therefore supplies the same comparisons at every drift. -/
namespace Classification.General.Radix

open HeightRows
variable {b m K L N g a : Nat} {C : Int}

theorem change_drift {P : Nat → Prop}
    (hb : 2≤b) (hK : 0<K) (control : ShiftControl b 0 K C (fun h _ => P h)) (e : Nat) :
    ShiftControl b e K C (fun h _ => P h) := by
  obtain ⟨l,u,q,j,a,hl,left,right,slope,source⟩ := control
  refine ⟨l,u,q,j,a,hl,left,right,slope,?_⟩
  intro d after pad
  have pos : 0<d := by omega
  let R := d+C.toNat
  obtain ⟨F,Bad,N,c,N₀,E,thin,cofinal⟩ := source d pos pad
  refine ⟨F,Bad,N,c,N₀+K+(b-1)*R,E,thin,?_⟩
  intro H
  obtain ⟨h,order,input⟩ := cofinal H
  refine ⟨h,order,?_⟩
  intro t n X Z ht ht' hn low high ha first error eq
  obtain ⟨moves,count,size,applyAt⟩ := input t n X Z ht ht' (by omega) low high ha first error eq
  refine ⟨moves,count,size,?_⟩
  intro r mem safe _ _
  have hp := pow_grows hb n
  have rows : 1≤b^n/K := by rw [Nat.le_div_iff_mul_le hK,Nat.one_mul];omega
  have lo := ((mem_interval (by omega : 0<b-1)).mp mem).1
  have := Nat.le_mul_of_pos_left (b^n) (by omega : 0<2*(b^n/K))
  have large : R<r := Nat.lt_of_mul_lt_mul_left (by omega : (b-1)*R<(b-1)*r)
  obtain ⟨Y,_,edge,_⟩ := BridgeBoundary.choose hb pos pad r large
  exact applyAt r mem safe Y edge

theorem Heights.all {o : Orbit b} {plan : Plan}
    (chosen : Heights o plan C L g N 0) (e : Nat) : Heights o plan C L g N e := by
  intro M₀
  obtain ⟨M,large,K,cut,source⟩ := chosen M₀
  have base := o.base
  have := Nat.le_trans (PreInner.denominator_large (by omega : 2≤b)) cut
  exact ⟨M,large,K,cut,change_drift (by omega) (by omega) source e⟩

/-- No quantification over physical starting values or drift remains.
The supplied data must work on every stable nonzero orbit. -/
def BaseInputs (b m : Nat) :=
  ∀ o : Orbit b, o.len≤m → ∃ D C N L g B, Crossing.Data o D C N L g B ∧
    Heights o (Crossing.layout b D C B) C L g N 0

theorem BaseInputs.all (src : BaseInputs b m) : Crossing.Inputs b m := by
  intro o fit
  obtain ⟨_,_,_,_,_,_,info,selected⟩ := src o fit
  exact ⟨_,_,_,_,_,_,info,selected.all⟩

theorem BaseInputs.classify (src : BaseInputs b m) (base : 257≤b)
    (eq : b-1=2^a*m) (odd : m%2=1) (e : Nat) : ExactCycles b m e :=
  src.all.classify base eq odd e

theorem trivial_factor (small : m≤1) : BaseInputs b m := by
  intro o fit
  have := o.width;omega

end Classification.General.Radix

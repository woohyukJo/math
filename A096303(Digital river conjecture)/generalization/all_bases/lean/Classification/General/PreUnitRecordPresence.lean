import Classification.General.PreUnitRecordProject

/-! A line witness has a high endpoint relative to its second
simple cut. A missing record there would force the endpoint below
eighteen cells. Predecessors pass existence down to every large
order without fixing the precision of the original witness. -/
namespace Classification.General.PreUnitRecord
open PreTerminal LinePortion

variable {b L U k H : Nat} {g : Int} {allow : Int → Prop} {f : Nat → Nat}

theorem Stage.from_witness (stage : Stage b g allow L U k)
    (line : Witness b (k+1) (k+1) 3 g allow f) : ∃ c, Record b g allow L U k c := by
  have hb := stage.base
  have large := stage.large
  have base : 2 ≤ b := by omega
  obtain ⟨start,near⟩ := line.endpoints base
  obtain ⟨p,phase,tag⟩ := line.labels
  let l := b^(k+1-3)
  let t := b^(k+1)-l
  have fit : 4*b^(k+1-3) ≤ b^(k-1) := by
    have le := Nat.mul_le_mul_right (b^(k+1-3)) (by omega : 4 ≤ b)
    rwa [← Nat.pow_succ',show (k+1-3).succ=k-1 by omega] at le
  have bound : b^(k-1) ≤ b^k := Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
  have big := Nat.mul_le_mul_right (b^k) hb
  rw [← Nat.pow_succ',Nat.succ_eq_add_one] at big
  have small : f l ≤ b^(k-1) := Nat.le_trans start fit
  have left : l ≤ 2*b^k := by unfold l; omega
  have right : 2*b^k ≤ t := by unfold t l; omega
  have high : 2*b^k ≤ f (2*b^k)+gap b U k := by
    apply Nat.le_of_not_gt
    intro below
    have low := stage.lowCase line.exactSteps phase tag left right (Nat.sub_le _ _) below
    omega
  obtain ⟨u,c,miss,event⟩ := first left high
  have last : u ≤ t := Nat.le_trans (by have := event.clock; omega : u ≤ 2*b^k) right
  exact ⟨c,stage.project (q:=1) (by omega) (by omega)
    (line.exactSteps.restrict (Nat.le_refl _) last) phase
    (tag.restrict (Nat.le_refl _) last) small
    (Nat.le_trans miss (gap_mono b U (Nat.le_succ _))) event⟩

theorem records_from_line (line : Realizes b g 0 allow)
    (stages : ∀ k ≥ H, Stage b g allow L U k) :
    ∀ k ≥ H, ∃ c, Record b g allow L U k c := by
  intro k hk
  have hb := (stages k hk).base
  have large : 2 < b^3 := Nat.lt_of_lt_of_le (show 2 < b by omega)
    (by simpa using Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 1 ≤ 3))
  obtain ⟨p,j,f,dp,_,gap,line⟩ := line 3 large (k+1)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ p)
  rw [show j=m+1 by omega] at line
  obtain ⟨c,seen⟩ := (stages m (by omega)).from_witness line
  suffices down : ∀ n ≥ k, ∀ y, Record b g allow L U n y →
      ∃ z, Record b g allow L U k z from down m (by omega) c seen
  intro n
  induction n with
  | zero =>
    intro le y got
    exact ⟨y,by rwa [show k=0 by omega]⟩
  | succ n ih =>
    intro le y got
    by_cases atK : n+1=k
    · exact ⟨y,atK ▸ got⟩
    obtain ⟨z,prev,_,_⟩ := (stages n (by omega)).predecessor got
    exact ih (by omega) z prev

end Classification.General.PreUnitRecord

import Classification.General.PreTerminal

/-!
A realized fast line supplies a record at every sufficiently high
order. Three digits of relative precision already put its initial
height in the small-entry range and separate its far end from the
low alternative. Projection along predecessors then fills the gaps
between witness orders.
-/
namespace Classification.General.PreTerminal

open LinePortion
variable {b L U k h H : Nat} {d g : Int} {allow : Int → Prop} {f : Nat → Nat}

theorem Stage.from_witness (stage : Stage b g d allow L U k)
    (line : Witness b (k+1) (k+2) 3 g allow f) : ∃ c, Record b g allow L U k c := by
  have hb := stage.base
  have large := stage.large
  have base : 2 ≤ b := by omega
  obtain ⟨start,near⟩ := line.endpoints base
  obtain ⟨p,phase,tag⟩ := line.labels
  let l := b^(k+1-3)
  let t := b^(k+1)-l
  have pos := Nat.pow_pos (n:=k) (by omega : 0 < b)
  have bound : l ≤ b^k := Nat.pow_le_pow_right (by omega : 0 < b) (by omega)
  have bound' : b^(k+2-3) ≤ b^k := Nat.pow_le_pow_right (by omega : 0 < b) (by omega)
  have big := Nat.mul_le_mul_right (b^k) hb
  rw [← Nat.pow_succ',Nat.succ_eq_add_one] at big
  have fit : 20*f l ≤ b^(k+1) := by unfold l; omega
  have left : l ≤ 2*b^k := by omega
  have right : 2*b^k ≤ t := by unfold t; omega
  have high : 2*b^(k+1) ≤ f (2*b^k)+gap b U k := by
    apply Nat.le_of_not_gt
    intro below
    have low := stage.lowCase line.exactSteps phase tag (Nat.le_trans left right) right
      (Nat.sub_le _ _) (by rwa [Nat.max_eq_right left])
    have tall := Nat.mul_le_mul_right (b^(k+1)) hb
    rw [← Nat.pow_succ' (n:=k+1),show (k+1).succ=k+2 by omega] at tall
    rw [Nat.add_mul,Nat.mul_assoc 3,← Nat.pow_succ' (n:=k+1),show (k+1).succ=k+2 by omega] at low
    omega
  obtain ⟨u,c,miss,event⟩ := first left high
  have last : u ≤ t := Nat.le_trans (by have := event.clock; omega : u ≤ 2*b^k) right
  exact ⟨c,stage.project (q:=1) (by omega) (by omega)
    (line.exactSteps.restrict (Nat.le_refl _) last) phase
    (tag.restrict (Nat.le_refl _) last) fit
    (Nat.le_trans miss (gap_mono b U (Nat.le_succ _))) event⟩

theorem records_from_line (line : Realizes b g 1 allow)
    (stages : ∀ k ≥ H, Stage b g d allow L U k) :
    ∀ k ≥ H, ∃ c, Record b g allow L U k c := by
  intro k hk
  have hb := (stages k hk).base
  have large : 2 < b^3 := Nat.lt_of_lt_of_le (show 2 < b by omega)
    (by simpa using Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 1 ≤ 3))
  obtain ⟨p,j,f,dp,_,gap,line⟩ := line 3 large (k+1)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ p)
  rw [show j=m+2 by omega] at line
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

end Classification.General.PreTerminal

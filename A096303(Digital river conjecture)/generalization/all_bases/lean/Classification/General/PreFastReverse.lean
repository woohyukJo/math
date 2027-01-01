import Classification.General.PreFastClimb

/-! A translated successful launch forces a record of the given
clock-one path. This is the contrapositive of the interval of
failures in FixedFastTransfer §4. -/
namespace Classification.General.PreFast
open PreTerminal (Mark)
open Physical.Pre (FastRecords)
open Matched

variable {r : Obstruction.Row} {D : Requests.Data} {b g i N L U k lo t : Nat}
    {p π : Int} {x y : Nat → Nat} {P : Mark → Prop}

theorem copied (hb : 2 ≤ b) (one : Path b g π 1 x) (two : Path b g p lo y)
    (small : lo ≤ b^k+1) (start : y (b^k+1)=b^(k+1)+x 1)
    (before : ∀ t, 1 ≤ t → t ≤ b^k → x t < b^(k+1)) :
    y (2*b^k)=b^(k+1)+x (b^k) := by
  have all (t : Nat) (low : 1 ≤ t) (high : t ≤ b^k) : y (b^k+t)=b^(k+1)+x t := by
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases first : t=0
      · subst t; exact start
      have prev := ih (by omega) (by omega)
      have state := digits_prefix hb 1 (k+1) _ (before t (by omega) (by omega))
      have clock := digits_prefix hb 1 k t high
      rw [Nat.one_mul] at state clock
      have step := two.step (b^k+t) (by omega)
      rw [Chart.positive,prev,state,clock] at step
      have next := one.step t (by omega)
      unfold Chart.positive at next
      rw [← Nat.add_assoc]
      omega
  rw [Nat.two_mul]
  exact all _ (Nat.pow_pos (by omega)) (Nat.le_refl _)

theorem feedback (data : FastRecords r D i g L U N P) (large : N ≤ k)
    (ok : Group r i π) (one : Path r.b g π 1 x)
    (small : x 1 ≤ PreTerminal.entry r.b L k)
    (map : Sends r.b g (Group r i) π k (x 1))
    (allowed : Group r i p) (rot : PreTag.roll r.b (r.b^k) p=π%↑(r.b-1))
    (source : Source r.b g k p lo y) (ready : Attached r.b N P lo y) :
    Attached r.b N P 1 x := by
  have stage := data.stage k large
  have hb := stage.base
  have := stage.large
  have := stage.smallEntry
  have := pow_grows stage.hb k
  have start := map allowed rot source
  obtain ⟨_,two,_,_,path⟩ := source
  have enter (t : Nat) (c : Mark) (low : PreTerminal.Tight r.b U (k+1) c)
      (event : PreTerminal.Event (r.b^k) (r.b^(k+1)) 1 t x c) :
      Attached r.b N P 1 x := by
    have mark : PreTerminal.Record r.b g (Group r i) L U k c :=
      ⟨low,1,t,x,π,small,one.portion (Nat.le_refl _),ok,one.phase stage.hb (Nat.le_refl _),event⟩
    exact ⟨k,large,t,event.ord,c,(data.fixed.same _ large _).mpr mark,
      by rw [Nat.one_mul]; exact event.clock,by rw [Nat.one_mul]; exact event.value⟩
  by_cases high : ∃ t, 1 ≤ t ∧ t ≤ r.b^k ∧ r.b^(k+1) ≤ x t
  · obtain ⟨t,l,u,hit⟩ := high
    obtain ⟨j,left,right,over,prior⟩ := WidePrice.crossing l (by omega) hit
    exact enter j ⟨r.b^k-j,x j-r.b^(k+1),0⟩ (Nat.zero_le _)
      ⟨by omega,by dsimp; omega,by dsimp; omega,Or.inl rfl,prior⟩
  have below (t : Nat) (l : 1 ≤ t) (u : t ≤ r.b^k) :=
    Nat.lt_of_not_ge fun h => high ⟨t,l,u,h⟩
  have endpt := copied stage.hb one path (by omega) start below
  have bound := near data path allowed large (by omega) (by decide : 1 ≤ 2) (by omega) ready
  have fit : r.b^(k+1) ≤ x (r.b^k)+PreTerminal.gap r.b U k := by omega
  obtain ⟨t,c,miss,event⟩ := PreTerminal.first (by omega : 1 ≤ r.b^k) fit
  exact enter t c (Nat.le_trans miss (PreTerminal.gap_mono r.b U (Nat.le_succ _))) event

end Classification.General.PreFast

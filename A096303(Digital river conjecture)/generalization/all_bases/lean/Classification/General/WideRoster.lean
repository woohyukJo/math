import Classification.General.WidePrice

/-!
Each of the width-three obligations fits the same two price tests.
Only the exponent-zero line at the lower coefficient is left open.
-/
namespace Classification.General.Physical.Post

open GroupTiming Launch Matched LinePortion OrderedCharge.Batch

def wideGuard (r : Obstruction.Row) (D : Requests.Data) (i : Nat) :=
  !needed r i || !(postWidth D (next r i) == 3) ||
    decide (43 ≤ r.b ∧ D.C+5 ≤ baseSpeed D (next r i))

theorem wide_checked :
    rows.all (fun p => (List.range p.1.groups).all (wideGuard p.1 p.2)) = true := by
  decide +kernel

variable {r : Obstruction.Row} {D : Requests.Data} {i : Nat}

theorem wide_facts (mem : (r,D) ∈ rows) (hi : i < r.groups)
    (use : needed r i = true) (width : postWidth D (next r i) = 3) :
    43 ≤ r.b ∧ r.b ≤ 127 ∧ D.C+5 ≤ baseSpeed D (next r i) ∧
      localFloor D (next r i) = D.C-1 := by
  have ok := List.all_eq_true.mp (List.all_eq_true.mp wide_checked _ mem) i
    (List.mem_range.mpr hi)
  simp only [wideGuard,use,width,beq_self_eq_true,Bool.not_true,Bool.false_or,
    decide_eq_true_eq] at ok
  have := width_options mem hi use
  exact ⟨ok.1,of_decide_eq_true (List.mem_filter.mp mem).2,ok.2,by omega⟩

/-- This is a condition on realized straight lines. It makes no
reference to order thresholds, endpoints or delay constants. -/
def WideUnits (r : Obstruction.Row) (D : Requests.Data) : Prop :=
  ∀ i < r.groups, needed r i = true → postWidth D (next r i) = 3 →
    ¬ Realizes r.b (D.C-1) 0 (Group r (next r i))

theorem WideUnits.cuts (unit : WideUnits r D) (mem : (r,D) ∈ rows)
    (peaks : PeakBatch.Peaks r D) (speed : Speeds r D)
    (hi : i < r.groups) (use : needed r i = true)
    (width : postWidth D (next r i) = 3) (L : Nat) :
    ∃ H, ∀ k ≥ H, WidePrice.Cuts r.b D.C (Group r (next r i)) L k := by
  have hr := row mem
  have B := bounds mem peaks speed
  have hg := next_lt hr i
  obtain ⟨hb,top,low,floor⟩ := wide_facts mem hi use width
  obtain ⟨K,peak⟩ := B.linear hr hg
  rw [floor] at peak
  apply WidePrice.eventually hb top (covered mem).shape.2.2.2.2.2.2.1
    (fun _ hk => rotates_group hr hk _) peak _ _ L
  · intro c line
    have := line.coefficient_lower (by omega) peak
    have ne : c ≠ D.C-1 := fun eq => unit i hi use width (eq ▸ line)
    omega
  · intro c line
    exact Int.le_trans low (B.slope_b _ hg c line)

end Classification.General.Physical.Post

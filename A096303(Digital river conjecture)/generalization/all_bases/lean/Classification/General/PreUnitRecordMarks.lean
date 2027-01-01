import Classification.General.PreUnitRecordStage

/-! The unit comparison has equal clock and position scales.
A link records ordinary motion across the last cell, stopping
at the first hit or at the deadline. -/
namespace Classification.General.PreUnitRecord
open PreTerminal

def Record (b : Nat) (g : Int) (allow : Int → Prop) (L U k : Nat) (c : Mark) : Prop :=
  Tight b U (k+1) c ∧ ∃ (lo hi : Nat) (x : Nat → Nat) (p : Int),
    x lo ≤ entry b L k ∧ ExactPortion b g lo hi x ∧ allow p ∧ PortionPhase b g lo hi x p ∧
    Event (b^k) (b^k) lo hi x c

/-- Witness a transition by an ordinary segment at the penultimate
cut of the next order. The preceding event fixes both its initial
time and state absolutely, so the resulting transition is functional. -/
def Link (b : Nat) (g : Int) (k : Nat) (c y : Mark) : Prop :=
  ∃ (lo hi : Nat) (x : Nat → Nat),
    lo+c.lead = (b-1)*b^k ∧ x lo+c.miss = (b-1)*b^k+c.gain ∧
    ExactPortion b g lo hi x ∧ Event (b*b^k) (b*b^k) lo hi x y

variable {b k L U : Nat} {g : Int} {allow : Int → Prop}
    {c y z : Mark}

private theorem identical (l : y.lead=z.lead) (a : y.gain=z.gain) (m : y.miss=z.miss) : y=z := by
  cases y; cases z
  simp only [Mark.mk.injEq]
  exact ⟨l,a,m⟩

theorem Link.unique (a : Link b g k c y) (e : Link b g k c z) : y = z := by
  obtain ⟨lo,hi,x,clock,value,path,one⟩ := a
  obtain ⟨u,j,f,time,state,run,two⟩ := e
  have : u=lo := by omega
  subst u
  have same : x lo = f lo := by omega
  have := one.time two path run same
  have := two.time one run path same.symm
  have : j=hi := by omega
  subst j
  have := agree path run same one.ord (Nat.le_refl _)
  have := one.clock
  have := one.value
  have := two.clock
  have := two.value
  have left := one.kind
  have right := two.kind
  apply identical <;> omega

theorem Stage.data (h : Stage b g allow L U k)
    (present : Record b g allow L U k c) :
    c.lead < b^k ∧ c.gain ≤ entry b L k ∧ c.miss ≤ gap b U (k+1) := by
  obtain ⟨miss,lo,hi,x,p,small,path,_,_,a⟩ := present
  unfold Tight at miss
  have := h.tiny
  have := entry_mono b L (by omega : k ≤ k+1)
  have := gap_mono b U (by omega : k+1 ≤ k+2)
  have val := a.value
  have time := a.clock
  have start : lo < hi := by
    by_cases eq : lo=hi
    · rw [eq] at small
      omega
    have := a.ord
    omega
  have step := path.growth h.hb (show lo ≤ hi-1 by omega) (by omega : hi-1 < hi)
    (a.below _ (by omega) (by omega))
  rw [Nat.sub_add_cancel (by omega : 1 ≤ hi)] at step
  have inc := Nat.mul_le_mul_left (b-1) (show k ≤ k+1 by omega)
  have := Nat.mul_le_mul_left b (show k+1 ≤ k+2 by omega)
  have := h.jump
  have := fresh b L k
  have := a.kind
  have := a.below (hi-1) (by omega) (by omega)
  omega

theorem Stage.finite (h : Stage b g allow L U k) :
    ∃ xs, Cover (Record b g allow L U) k xs := by
  let xs := (List.range (b^k)).flatMap fun lead =>
    (List.range (entry b L k+1)).flatMap fun gain =>
      (List.range (gap b U (k+1)+1)).map fun miss => Mark.mk lead gain miss
  refine ⟨xs,?_⟩
  intro c present
  obtain ⟨clk,high,low⟩ := h.data present
  exact List.mem_flatMap.mpr ⟨c.lead,List.mem_range.mpr clk,
    List.mem_flatMap.mpr ⟨c.gain,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨c.miss,List.mem_range.mpr (by omega),rfl⟩⟩⟩

end Classification.General.PreUnitRecord

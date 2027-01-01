import Classification.General.PreTerminalShift
import Classification.General.PreTerminalCover

/-! An endpoint is stored by its time lead and overshoot at a first
hit, or by its deficit at the deadline. Continuation needs neither
a bound on the cardinality uniform in k nor a choice of phase. -/
namespace Classification.General.PreTerminal
open Matched Projection

structure Mark where
  lead : Nat
  gain : Nat
  miss : Nat

structure Event (T Y lo hi : Nat) (x : Nat → Nat) (c : Mark) : Prop where
  ord : lo ≤ hi
  clock : hi+c.lead = T
  value : x hi+c.miss = Y+c.gain
  kind : c.miss = 0 ∨ (c.lead = 0 ∧ c.gain = 0)
  below : ∀ t, lo ≤ t → t < hi → x t < Y

def Tight (b U k : Nat) (c : Mark) := c.miss ≤ gap b U k

def Record (b : Nat) (g : Int) (allow : Int → Prop) (L U k : Nat) (c : Mark) : Prop :=
  Tight b U (k+1) c ∧ ∃ (lo hi : Nat) (x : Nat → Nat) (p : Int),
    x lo ≤ entry b L k ∧ ExactPortion b g lo hi x ∧ allow p ∧ PortionPhase b g lo hi x p ∧
    Event (b^k) (b^(k+1)) lo hi x c

/-- Witness a transition by an ordinary segment at the penultimate
cut of the next order. The preceding event fixes both its initial
time and state absolutely, so the resulting transition is functional. -/
def Link (b : Nat) (g : Int) (k : Nat) (c y : Mark) : Prop :=
  ∃ (lo hi : Nat) (x : Nat → Nat),
    lo+c.lead = (b-1)*b^k ∧ x lo+c.miss = (b-1)*b^(k+1)+c.gain ∧
    ExactPortion b g lo hi x ∧ Event (b*b^k) (b*b^(k+1)) lo hi x y

variable {b k L U T Y lo hi j D : Nat} {d g : Int} {allow : Int → Prop}
    {x f : Nat → Nat} {c y z : Mark}

theorem first (ord : lo ≤ T) (near : Y ≤ x T+D) :
    ∃ t c, c.miss ≤ D ∧ Event T Y lo t x c := by
  by_cases initial : Y ≤ x lo
  · exact ⟨lo,⟨T-lo,x lo-Y,0⟩,Nat.zero_le _,Nat.le_refl _,by dsimp; omega,
      by dsimp; omega,Or.inl rfl,by intros; omega⟩
  by_cases hit : ∃ j, lo ≤ j ∧ j ≤ T ∧ Y ≤ x j
  · obtain ⟨s,l,u,high⟩ := hit
    obtain ⟨t,lt,ut,top,before⟩ := WidePrice.crossing l (by omega) high
    exact ⟨t,⟨T-t,x t-Y,0⟩,Nat.zero_le _,Nat.le_of_lt lt,
      by dsimp; omega,by dsimp; omega,Or.inl rfl,before⟩
  have low : x T < Y := Nat.lt_of_not_ge (fun bad => hit ⟨T,ord,Nat.le_refl _,bad⟩)
  exact ⟨T,⟨0,0,Y-x T⟩,by dsimp; omega,ord,rfl,by dsimp; omega,Or.inr ⟨rfl,rfl⟩,
    fun i l u => Nat.lt_of_not_ge (fun bad => hit ⟨i,l,by omega,bad⟩)⟩

theorem agree (path : ExactPortion b g lo hi x) (run : ExactPortion b g lo j f)
    (initial : x lo = f lo) (ord : lo ≤ hi) (last : hi ≤ j) : x hi = f hi := by
  induction hi with
  | zero => rwa [show 0 = lo by omega]
  | succ t ih =>
    by_cases stop : t+1=lo
    · exact stop.symm ▸ initial
    have same := ih (path.restrict (Nat.le_refl _) (Nat.le_succ _)) (by omega) (by omega)
    have step := path t (by omega) (by omega)
    rw [same,← run t (by omega) last] at step
    exact Int.ofNat_inj.mp step

theorem Event.time (a : Event T Y lo hi x y) (e : Event T Y lo j f z)
    (path : ExactPortion b g lo hi x) (run : ExactPortion b g lo j f) (initial : x lo = f lo) :
    j ≤ hi := by
  apply Nat.le_of_not_gt
  intro short
  have ord := a.ord
  have low := e.below hi ord short
  rw [← agree path run initial ord (Nat.le_of_lt short)] at low
  have := a.clock
  have := e.clock
  have := a.value
  rcases a.kind with h|h <;> omega

private theorem Mark.eq (l : y.lead=z.lead) (a : y.gain=z.gain) (m : y.miss=z.miss) : y=z := by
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
  apply Mark.eq <;> omega

theorem Stage.data (h : Stage b g d allow L U k)
    (present : Record b g allow L U k c) :
    c.lead < b^k ∧ c.gain ≤ entry b L k ∧ c.miss ≤ gap b U (k+1) := by
  obtain ⟨miss,lo,hi,x,p,small,path,_,_,a⟩ := present
  unfold Tight at miss
  have := h.small
  have := h.smallEntry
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
  have inc := Nat.mul_le_mul_left (b-1) (show k+1 ≤ k+2 by omega)
  have := h.jump
  have := fresh b L k
  have := a.kind
  have := a.below (hi-1) (by omega) (by omega)
  omega

theorem Stage.finite (h : Stage b g d allow L U k) :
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

end Classification.General.PreTerminal

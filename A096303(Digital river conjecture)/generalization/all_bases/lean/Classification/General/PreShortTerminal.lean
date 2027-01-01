import Classification.General.PreShortTail

/-! A shortened version of the terminal alternative, applied to the
b−8 cells after removal of the clock prefix eight. The high case is
impossible because a crossing of the simple target was excluded. -/
namespace Classification.General.PreShort

open PreTerminal

variable {b g L U k K : Nat} {d : Int} {allow : Int → Prop}

def Terminal (b g : Nat) (allow : Int → Prop) (k : Nat) : Prop :=
  ∀ {lo : Nat} {x : Nat → Nat} {p : Int},
    lo ≤ (b-8)*b^k → 20*x lo ≤ b^(k+1) →
    ExactPortion b g lo ((b-8)*b^k) x → allow p → PortionPhase b g lo ((b-8)*b^k) x p →
    (∀ t, lo ≤ t → t ≤ (b-8)*b^k → x t < (b-10)*b^(k+1)) →
    10*x ((b-8)*b^k) ≤ (20+3*b)*b^(k+1)

theorem terminal (h : Stage b g d allow L U k) (stable : Stable b g allow L U k) :
    Terminal b g allow k := by
  intro lo x p ord small path ok phase under
  have hb := h.base
  have two := Nat.mul_le_mul_right (b^k) (by omega : 2 ≤ b-8)
  have stop : (b-8)*b^k ≤ b^(k+1) := by
    rw [Nat.pow_succ']
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  by_cases behind : x (max lo (2*b^k)) + gap b U k < 2*b^(k+1)
  · exact h.lowCase path ok phase ord two stop behind
  have start : lo ≤ 2*b^k := by
    apply Nat.le_of_not_gt
    intro late
    rw [Nat.max_eq_left (Nat.le_of_lt late)] at behind
    have := h.smallGap
    omega
  rw [Nat.max_eq_right start] at behind
  obtain ⟨t,c,miss,a⟩ := first start (Nat.le_of_not_gt behind)
  have time := a.clock
  have limit : t ≤ (b-8)*b^k := by omega
  have present := h.project (q := 1) (by decide) (by omega)
    (path.restrict (Nat.le_refl _) limit) ok (phase.restrict (Nat.le_refl _) limit) small
    (c := c) (Nat.le_trans miss (gap_mono b U (by omega : k ≤ k+1))) a
  obtain ⟨j,y,hj,hj',next,_,value⟩ := h.chain stable present (by decide : 2 ≤ 2)
    (by omega : 2 ≤ b-8) (by omega) (path.restrict a.ord (Nat.le_refl _))
    ⟨a.clock,a.value⟩ (Nat.le_refl _)
  have lo' := a.ord
  have upper := under j (by omega) hj'
  have loss := Nat.le_trans next.1 (gap_mono b U (by omega : k+1 ≤ k+2))
  have cost := h.small
  rw [Nat.sub_mul] at value upper
  omega

theorem Input.terminal (src : Input b g K d allow) :
    ∃ N, ∀ k ≥ N, Terminal b g allow k := by
  have hb := src.base
  have hg := src.high
  have large := src.low
  have high : (g : Int) ≤ ↑b := by omega
  have delay : Delay b g allow :=
    PreDelay.bound hb src.top src.span high src.rot src.peak src.speed
  obtain ⟨U,N,all⟩ := stages hb (by have := src.span;omega) src.below (by omega) high src.rot src.peak src.speed delay
  obtain ⟨H,room,stable⟩ := stabilize all
  refine ⟨H,?_⟩
  intro k hk lo x p ord
  exact PreShort.terminal (all k (by omega)) (stable k hk) (x := x) (p := p) ord

end Classification.General.PreShort

import Classification.General.PreLongRoom

/-! An ordinary portion at g cannot cross a large simple target
late. With no preceding crossing its last value is small. -/
namespace Classification.General.PreLong

open PreTerminal Matched

variable {b H k K g L n i s t u v P : Nat} {c A p : Int} {allow : Int → Prop}
    {x : Nat → Nat} {X : Nat → Nat → Nat}

def Terminal (b g : Nat) (allow : Int → Prop) (k : Nat) :=
  ∀ {j lo hi : Nat} {x : Nat → Nat} {p : Int}, 2 ≤ j → j < b →
    lo ≤ hi → (j+1)*b^k < hi → hi ≤ b^(k+1) → 20*x lo ≤ b^(k+1) →
    ExactPortion b g lo hi x → allow p → PortionPhase b g lo hi x p →
    (∀ t, lo ≤ t → t < hi → x t < j*b^(k+1)) →
      10*x hi ≤ (20+3*b)*b^(k+1)

theorem terminal {U : Nat} (h : Stage b g c allow K U k) (stable : Stable b g allow K U k) :
    Terminal b g allow k := by
  intro j lo hi x p hj cap ord late stop small path ok phase prior
  have hb := h.base
  have two := Nat.mul_le_mul_right (b^k) (by omega : 2 ≤ j+1)
  by_cases behind : x (max lo (2*b^k)) + gap b U k < 2*b^(k+1)
  · exact h.lowCase path ok phase ord (by omega) stop behind
  have start : lo ≤ 2*b^k := by
    apply Nat.le_of_not_gt
    intro more
    rw [Nat.max_eq_left (Nat.le_of_lt more)] at behind
    have := h.smallGap
    omega
  rw [Nat.max_eq_right start] at behind
  obtain ⟨t,c',miss,a⟩ := first start (Nat.le_of_not_gt behind)
  have time := a.clock
  have bound : t ≤ hi := by omega
  have seen := h.project (q := 1) (by decide) (by omega)
    (path.restrict (Nat.le_refl _) bound) ok (phase.restrict (Nat.le_refl _) bound) small
    (c := c') (Nat.le_trans miss (gap_mono b U (by omega : k ≤ k+1))) a
  obtain ⟨i,y,l,_,rec',clock,value⟩ := h.chain stable seen (by decide : 2 ≤ 2)
    (by omega : 2 ≤ j+1) cap (path.restrict a.ord (Nat.le_refl _))
    ⟨a.clock,a.value⟩ (Nat.le_of_lt late)
  have := a.ord
  have := prior i (by omega) (by omega)
  have loss := Nat.le_trans rec'.1 (gap_mono b U (by omega : k+1 ≤ k+2))
  have cost := h.small
  rw [Nat.succ_mul] at value
  omega

structure Plan (b H g K : Nat) (c : Int) (allow : Int → Prop) : Prop where
  src : PreShort.Input b g K c allow
  room : Room b H K
  deny : ∀ i, 1 ≤ i → i+2 ≤ span g c →
    PreObserve.Exclusion b (coefficient g i-4) allow 0
      (delay (span g c) i) (4+budget b i) (H-1)
  small : Terminal b g allow (H-1)
  force : ∀ j, 1 ≤ j → j < b → ∀ (p : Int) (x : Nat → Int), allow p →
    Chart.Normal b g ⟨0,x 0⟩ p → ↑(b^H : Nat) ≤ 1000*x 0 →
    (∀ t, t < (j+1)*b^(H-1) → 0 ≤ x t → x (t+1) = Chart.positive b g t (x t).toNat) →
    ∃ t ≤ (j+1)*b^(H-1), (↑(j*b^H : Nat) : Int) ≤ x t

theorem plans (src : PreShort.Input b g K c allow) : ∃ N, ∀ H ≥ N, Plan b H g K c allow := by
  have hb := src.base
  have low := src.low
  have high := src.high
  have cap : (g : Int) ≤ ↑b := by omega
  have delay' : Delay b g allow := PreDelay.bound hb src.top src.span cap src.rot src.peak src.speed
  obtain ⟨U,J,grid⟩ := stages hb (by have := src.span;omega) src.below (by omega) cap src.rot src.peak src.speed delay'
  obtain ⟨M,large,stable⟩ := stabilize grid
  obtain ⟨P,test⟩ := early src
  obtain ⟨Q,space⟩ := rooms hb K
  obtain ⟨R,F,pass⟩ := src.pass
  refine ⟨M+P+Q+R+1000*F+1,?_⟩
  intro H hH
  refine ⟨src,space _ (by omega),?_,?_,?_⟩
  · intro i l h lo hi lead excess x p hit
    exact test (H-1) (by omega) i l h hit
  · intro j lo hi x p hj
    exact terminal (grid (H-1) (by omega)) (stable _ (by omega)) (lo := lo) (hi := hi)
      (x := x) (p := p) hj
  intro j hj small p x ok norm start move
  have := pow_grows (by omega : 2 ≤ b) H
  have result := pass (H-1) (by omega) j hj small p x ok norm (by omega) move
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ H)] at result

end Classification.General.PreLong

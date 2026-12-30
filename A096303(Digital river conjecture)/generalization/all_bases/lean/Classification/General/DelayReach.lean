import Classification.General.DelayEndpoint

/-!
The reach field of Physical.Exits. Block two uses a single leading
time digit and then a one-unit delay. Every higher block can remove
the whole leading digit at once.
-/
namespace Classification.General.Physical

open FiniteEntrance Launch

variable {r : Obstruction.Row} {D : Requests.Data} {F : Data r D}
  {e d0 h Y x k N I M L : Nat}

/-- The preceding block must accept one digit of width after block two
and j digits after block j for j ≥ 3, in every incoming group. -/
def Feed (F : Data r D) : Prop :=
  ∀ j, 1 ≤ j → j < r.J → ∀ i < r.groups, beta (j+1) ≤ F.left j i

theorem feed_of_maxLeft (hr : r ∈ Obstruction.rows) (covered : Requests.Covered r D)
    (width : ∀ j, 1 ≤ j → j < r.J → ∀ i < r.groups, F.left j i = maxLeft r D j) :
    Feed F := by
  intro j hj small i hi
  rw [width j hj small i hi]
  have := (maxLeft_spec hr covered small).1
  unfold beta
  split <;> omega

private theorem two_start_lt {b : Nat} (hb : 11 ≤ b) (hh : 1 ≤ h) :
    b^(h-1)+b^(h-2) < b^h := by
  have := width_lt (by omega : 2 ≤ b) hh (by omega : 2 < b)
  have := Nat.pow_le_pow_right (by omega : 0 < b) (by omega : h-2 ≤ h-1)
  omega

/-- For this placement, any failure to enter the preceding block in
the accepted window forces a signed hold strictly after the cut. -/
theorem exits_reach (hr : r ∈ Obstruction.rows)
    (plan : DelayPlan r.b L I M D.C (AllPhases r)) (hh : delayCutoff r.b L ≤ h)
    (feed : Feed F) (edge : BridgeBoundary r.b e d0 h Y D.C) (hx : Permitted e x)
    (cut : entryCutoff r.b d0 x D.C < h)
    (limit : Reverse.Bounded r.b (-D.C) ((r.b-1)*h+D.C.natAbs) (smallWidth r.b h))
    (room : smallWidth r.b h ≤ r.b^h) (phase : (2^k*r.x+(x+e))%(r.b-1) = 0) :
    ∀ j, 2 ≤ j → j ≤ r.J → ¬ Entry F e h Y x k N (j-1) →
      ∃ s, BlockMark r.b e h Y x D.C j s ∧ AfterCut r D e h Y x j s := by
  intro j hj top miss
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : j ≠ 0)
  have hb := plan.base
  have wide := feed j (by omega) (by omega)
  have enough := cutoff_order hh
  have pos : 1 ≤ h := by omega
  by_cases two : j = 1
  · subst j
    have low : beta (1+1)*r.b^(h-1) ≤ r.b^(h-1)+r.b^(h-2) := by
      simp [beta]
    exact reached_or_mark (j := 1) (L := 1) hr edge hx cut limit room phase top low
      (two_start_lt hb pos) wide (plan.two_end hh) miss
  have space := row_preceding hr
  have small : j+1 < r.b := by omega
  have count : beta (j+1) = j+1 := if_neg (by omega)
  rw [count] at wide
  have low : beta (j+1)*r.b^(h-1) ≤ (j+1)*r.b^(h-1) := by
    rw [count]
    exact Nat.le_refl _
  have terminal := ordinary_end (plan.kits (h-1) (by omega)) pos
    (Nat.succ_pos j) small plan.high
  exact reached_or_mark hr edge hx cut limit room phase top low
    (width_lt (by omega) pos small) wide terminal miss

/-- A uniform height cutoff for the reach field. The only comparison
input is the common early condition on the entire normalized row.
No premise on the prices or on later passage tests is needed. -/
theorem eventual_reach (hr : r ∈ Obstruction.rows) (covered : Requests.Covered r D)
    (early : Early r.b D.C (AllPhases r)) (feed : Feed F) :
    ∃ H : Nat, ∀ h ≥ H, ∀ {e d0 Y x k N : Nat},
      BridgeBoundary r.b e d0 h Y D.C → Permitted e x →
      entryCutoff r.b d0 x D.C < h → (2^k*r.x+(x+e))%(r.b-1) = 0 →
      ∀ j, 2 ≤ j → j ≤ r.J → ¬ Entry F e h Y x k N (j-1) →
        ∃ s, BlockMark r.b e h Y x D.C j s ∧ AfterCut r D e h Y x j s := by
  have hb := (Obstruction.row_radix hr).1
  obtain ⟨L,I,M,plan⟩ := early.delay_plan hb (high_margin hr covered)
    (p₀ := 0) (fun p _ => all_rotate r (r.b^p))
  obtain ⟨H,reverse⟩ := eventual_reverse_bounds (by omega : 3 ≤ r.b) D.C (k := 1) (by decide)
  refine ⟨delayCutoff r.b L + H,?_⟩
  intro h hh e d0 Y x k N edge hx cut phase
  have both := reverse h (by omega)
  rw [Nat.div_one] at both
  exact exits_reach hr plan (by omega) feed edge hx cut both.1 both.2 phase

end Classification.General.Physical

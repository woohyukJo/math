import Classification.General.DelayReach

/-!
A second hold in block zero supplies a fresh terminal entry. If the
first is the only one, the physical input of every subsequent clock
is shifted by one. This remains true at the last possible clock,
where the input index can already be P.
-/

namespace Classification.General

namespace Launch

variable {b h I M t : Nat} {A : Int} {allow : Int → Prop} {X : Nat → Int}

/-- A fresh nonnegative start at clock zero or one forces a hold.
Before that start, fill the unavailable clocks by nonnegative values.
They are never used for a transition or for the phase. -/
theorem Kit.no_free_start (kit : Kit b h I M A allow)
    (run : Free b h A allow X t (b^h)) (early : t ≤ 1) (initial : 0 ≤ X t) : False := by
  let x := fun j => if t ≤ j then X j else (0 : Int)
  have agrees (j) (hj : t ≤ j) : x j = X j := if_pos hj
  have hb := kit.base
  have short := kit.short
  have enough := kit.initial
  have repair : Restore b h I A x := by
    intro j hj _ neg
    have prev : t ≤ j := by
      apply Classical.byContradiction
      intro bad
      rw [show x j = 0 from if_neg bad] at neg
      omega
    rw [agrees _ prev] at neg
    rw [agrees _ prev, agrees _ (by omega), run.steps _ prev (by omega)]
    simp only [Chart.raw,if_neg (Int.not_le.mpr neg),Chart.negative]
    have := digits_le_value (by omega : 2 ≤ b) (j+1)
    omega
  have pos : 0 ≤ x t := by rw [agrees _ (Nat.le_refl _)]; exact initial
  obtain ⟨i,lo,hi,hit⟩ := (kit.warm h (Nat.le_refl _)).ordinary (by omega)
    repair kit.early (by omega) (by omega) pos (.inl early)
    (by
      intro j l u
      rw [agrees _ l]
      exact run.tag _ l (by omega))
    (by
      intro j l u positive _
      rw [agrees _ l] at positive
      rw [agrees _ l, agrees _ (by omega),run.steps _ l u]
      simp only [Chart.raw,if_pos positive])
  rw [agrees _ lo] at hit
  exact Int.not_le.mpr (run.top i lo hi) hit

end Launch

namespace FiniteEntrance

open Chart Physical Launch

variable {r : Obstruction.Row} {e d0 h Y x k t u i U I M N : Nat} {A : Int}

theorem group_all {g : Nat} (z : Int) (mem : Matched.Group r g z) : AllPhases r z := by
  obtain ⟨s,_,rfl⟩ := mem
  exact ⟨s,trivial,rfl⟩

/-- Retain both the physical block and the normalized group on the
tail after a unique first hold. A start at its reset is nonnegative. -/
theorem FirstEntry.after_one (E : FirstEntry r.b e h Y x 0 A t u)
    (edge : BridgeBoundary r.b e d0 h Y A) (hb : 11 ≤ r.b)
    (phase : (2^k*r.x+(x+e)) % (r.b-1) = 0)
    (limit : Reverse.Bounded r.b (-A) ((r.b-1)*h+A.natAbs) (smallWidth r.b h))
    (room : smallWidth r.b h ≤ r.b^h)
    (first : LeftLaunch.FirstHold r.b (r.b^h) ((r.b-1)*h) u A i)
    (early : i ≤ U) (fit : U < r.b^h) (miss : ¬ FreshMark r.b e h Y x A) :
    ∃ X, Free r.b h A (Matched.Group r (Obstruction.nextGroup r.table (arrival r k t)))
        X U (r.b^h) ∧ WaitLevel.Close r.b 0 h (X U) ∧ (U = i → 0 ≤ X U) := by
  have hb3 : 3 ≤ r.b := by omega
  have hj : 0 < r.b := by omega
  have zero : A+↑(0 : Nat) = A := by omega
  have hit : Holds r.b (r.b^h) ((r.b-1)*h) (A+↑(0 : Nat)) (stateAt r.b h A 0 u i) := by
    unfold stateAt
    rw [zero]
    exact first.hit
  have clk : (stateAt r.b h A 0 u i).clock = i := by
    unfold stateAt
    rw [zero]
    exact first.clock _ (Nat.le_refl _)
  have mark := E.mark_of_early_hold edge hb3 hj limit (Nat.le_refl _) room (by omega) hit
  have one : countAt r.b h A 0 u (i+1) = 1 := by
    have ticks := state_clock r.b h A 0 u i
    have no : countAt r.b h A 0 u i = 0 := by omega
    unfold stateAt at hit
    rw [countAt,holdCount,if_pos hit]
    exact congrArg (· + 1) no
  have plain (l) (lo : i+1 ≤ l) (hi : l < r.b^h+1) :
      ¬ Holds r.b (r.b^h) ((r.b-1)*h) (A+↑(0 : Nat)) (stateAt r.b h A 0 u l) := by
    intro held
    have count := countAt_mono r.b h A 0 u lo
    have tick := state_clock r.b h A 0 u l
    have later := E.mark_of_clock_hold edge hb3 hj limit (Nat.le_refl _) room (by omega) held
    exact miss (later.fresh_of_previous ⟨_,by omega,mark⟩)
  have single (l) (lo : i+1 ≤ l) (hi : l ≤ r.b^h+1) : countAt r.b h A 0 u l = 1 :=
    Eq.trans (Chart.count_constant lo (fun n nl nh => plain n nl (by omega))) one
  have total := single _ (by omega) (Nat.le_refl _)
  have clock := state_clock r.b h A 0 u (r.b^h+1)
  rw [total] at clock
  have tag : preGroup r h k A 0 t u (r.b^h+1) =
      Obstruction.nextGroup r.table (arrival r k t) := by
    rw [preGroup,total]
    change _ = ((k+(t+1)) % r.groups + 1) % r.groups
    rw [Nat.mod_add_mod]
  have free := E.free_of_count (U:=U)
    (allow:=fun g => g = Obstruction.nextGroup r.table (arrival r k t)) edge hb3 hj phase
    (Nat.add_right_cancel clock) tag (fun l lo hi => plain l (by omega) hi)
  rw [zero] at free
  refine ⟨_,free,?_,?_⟩
  · have tick := state_clock r.b h A 0 u (U+1)
    rw [single _ (by omega) (by omega)] at tick
    have bound := E.depth_at_clock (i:=U+1) edge hb3 hj limit (Nat.le_refl _) room (by omega)
    have := Nat.mul_le_mul_right h (by omega : 4 ≤ r.b-1)
    unfold smallWidth at bound
    rw [tailDepth,total]
    unfold WaitLevel.Close
    omega
  intro eq
  rw [tailDepth,total,eq]
  obtain ⟨_,S,_⟩ := edge.chart hb3 hj
  have upper := S.run_upper (s:=enter (r.b^h) u) (by simp only [enter]; omega) i
  exact (S.reset upper hit).2.2.1

/-- The ordinary left exit at the end of block one is already
within 3H/2. Its first hold restarts the chart at clock zero or one,
so it cannot be the last hold. -/
theorem FirstEntry.narrow_fresh (E : FirstEntry r.b e h Y x 0 A t u)
    (edge : BridgeBoundary r.b e d0 h Y A)
    (phase : (2^k*r.x+(x+e)) % (r.b-1) = 0)
    (limit : Reverse.Bounded r.b (-A) ((r.b-1)*h+A.natAbs) (smallWidth r.b h))
    (room : smallWidth r.b h ≤ r.b^h)
    (kit : Kit r.b h I M A (AllPhases r)) (hh : 24 ≤ h)
    (margin : (Reverse.margin r.b : Int) ≤ A + ↑(r.b-1 : Nat))
    (entry : 2*u ≤ 3*((r.b-1)*h)) : FreshMark r.b e h Y x A := by
  obtain ⟨i,small,first⟩ := LeftLaunch.narrow_hold kit.base hh margin entry
  apply Classical.byContradiction
  intro miss
  have hb := kit.base
  have size := pow_grows (by omega : 2 ≤ r.b) h
  obtain ⟨X,run,_,pos⟩ := E.after_one edge hb phase limit room first
    (Nat.le_refl i) (by omega) miss
  exact kit.no_free_start (run.enlarge group_all) small (pos rfl)

/-- The larger left exit needs the early condition one unit lower
in the group *after* the first hold. At P-Q the common coefficient
takes over, forcing a second hold. -/
theorem FirstEntry.extra_fresh {I' M' : Nat} (E : FirstEntry r.b e h Y x 0 A t u)
    (edge : BridgeBoundary r.b e d0 h Y A)
    (phase : (2^k*r.x+(x+e)) % (r.b-1) = 0)
    (limit : Reverse.Bounded r.b (-A) ((r.b-1)*h+A.natAbs) (smallWidth r.b h))
    (room : smallWidth r.b h ≤ r.b^h)
    (last : Kit r.b (h-1) I' M' A (AllPhases r)) (hh : 24 ≤ h)
    (plan : DelayPlan r.b N I M (A-1)
      (Matched.Group r (Obstruction.nextGroup r.table (arrival r k t))))
    (large : delayCutoff r.b N ≤ h)
    (entry : 2*u ≤ 2*r.b^(h-1) + 3*((r.b-1)*h)) :
    FreshMark r.b e h Y x A := by
  have hb := last.base
  have high := plan.high
  obtain ⟨i,small,_,first⟩ := LeftLaunch.first_hold (A:=A) (u:=u)
    hb hh (Nat.le_refl 1) (by omega) (by omega) (by simpa using entry)
  apply Classical.byContradiction
  intro miss
  have fit : 1*r.b^(h-2) < r.b^h := by
    rw [Nat.one_mul]
    exact Nat.pow_lt_pow_of_lt (by omega) (by omega)
  obtain ⟨X,run,close,_⟩ := E.after_one edge hb phase limit room first small fit miss
  have eq : A-1+↑(1 : Nat) = A := by omega
  have fire := plan.forces_at_cut large (Nat.le_refl 1) (by decide)
    (X:=X) group_all (I':=I') (M':=M')
  rw [eq] at fire
  exact fire last run close

end FiniteEntrance
end Classification.General

import Classification.General.PreApproach
import Classification.General.PreObserve

/-!
Remove an independent number of leading cells in space and time on
the final excess. The vertical translation is valid throughout the
whole leading digit, even if the excess occupies several cells.
-/
namespace Classification.General.Physical.Pre

open Matched

variable {b h k lo hi v t u J s T E Y τ w : Nat} {A p : Int} {x : Nat → Nat}

theorem shift_position (hb : 2 ≤ b) (hh : 1 ≤ h) (hj : J < b) (le : lo ≤ hi)
    (run : ExactPortion b A lo hi x) (ph : PortionPhase b A lo hi x p)
    (above : ∀ t, lo ≤ t → t ≤ hi → J*b^(h-1) ≤ x t)
    (below : ∀ t, lo ≤ t → t < hi → x t < b^h) :
    let f := fun t => x t-J*b^(h-1)
    ExactPortion b (A+J) lo hi f ∧ PortionPhase b (A+J) lo hi f p := by
  let f := fun t => x t-J*b^(h-1)
  have seg : ExactPortion b (A+J) lo hi f := by
    intro i l u
    have first := above i l (Nat.le_of_lt u)
    have second := above (i+1) (by omega) u
    have split := digits_top (q:=J) hb hh
      (t:=x i-J*b^(h-1)) (by rw [Nat.add_sub_of_le first]; exact below _ l u)
    rw [Nat.add_sub_of_le first] at split
    have act := run i l u
    unfold Chart.positive at act
    rw [split,Int.ofNat_add] at act
    unfold Chart.positive f
    omega
  refine ⟨seg,seg.phase hb ?_⟩
  have ht := normal_drop (x:=x) hb (Nat.zero_le _) (above lo (Nat.le_refl _) le)
    (ph lo (Nat.le_refl _) le)
  simpa only [coefficient,digits_shift hb,digits_small hb _ hj,digits_zero,Int.ofNat_zero,
    Int.sub_zero,Nat.sub_zero,Int.pow_zero,Int.one_mul,drop,Nat.zero_add] using ht

theorem excess (run : PortionHit b A (b^h) lo hi x τ w) (hb : 2 ≤ b)
    (inside : lo ≤ t) (after : s ≤ t) (endpt : t < hi)
    (pos : 0 < s) (jump : (b-1)*h+A.toNat ≤ E) (init : lo=0 ∨ x lo ≤ E)
    (large : Y ≤ x t) :
    ∃ v, s ≤ v ∧ lo ≤ v ∧ v ≤ t ∧ (v=s ∨ x v ≤ Y+E) ∧
      ∀ i, v ≤ i → i ≤ t → Y ≤ x i := by
  by_cases first : s ≤ lo
  · have small := init.resolve_left (by omega)
    obtain ⟨v,hv,last,low,above⟩ := run.excess_start hb (Nat.le_refl _) inside
      (Nat.le_of_lt endpt) (show x lo ≤ Y+E by omega) jump large
    exact ⟨v,by omega,hv,last,.inr low,above⟩
  by_cases all : ∀ i, s ≤ i → i ≤ t → Y ≤ x i
  · exact ⟨s,Nat.le_refl _,by omega,after,.inl rfl,all⟩
  apply Classical.byContradiction
  intro no
  apply all
  intro i l g
  apply Nat.le_of_not_gt
  intro lt
  obtain ⟨v,hv,last,low,above⟩ := run.excess_start hb (show lo ≤ i by omega) g
    (Nat.le_of_lt endpt) (show x i ≤ Y+E by omega) jump large
  exact no ⟨v,by omega,by omega,last,.inr low,above⟩

theorem pivot (hb : 2 ≤ b) (hh : 1 ≤ h) (hs : s < b) (hj : J < b)
    (start : s*b^(h-1) ≤ v) (endAt : v ≤ t) (stop : t ≤ b^h)
    (run : ExactPortion b A v t x) (phase : PortionPhase b A v t x p)
    (above : ∀ i, v ≤ i → i ≤ t → J*b^(h-1) ≤ x i)
    (below : ∀ i, v ≤ i → i < t → x i < b^h) :
    let f := drop (s*b^(h-1)) (J*b^(h-1)) x
    let q := (2 : Int)^(s*b^(h-1))*p
    ExactPortion b (A+J-s) (v-s*b^(h-1)) (t-s*b^(h-1)) f ∧
    PortionPhase b (A+J-s) (v-s*b^(h-1)) (t-s*b^(h-1)) f q := by
  obtain ⟨exactStep,tag⟩ := shift_position hb hh hj endAt run phase above below
  have newRun := drop_top hb hh exactStep start stop
  have newTag := drop_top_phase hb hh hs exactStep tag endAt start stop
  refine ⟨?_,?_⟩
  · intro i l u
    have h := newRun i l u
    simpa only [drop,Nat.sub_zero] using h
  intro i l u
  have h := newTag i l u
  simpa only [drop,Nat.sub_zero] using h

end Classification.General.Physical.Pre

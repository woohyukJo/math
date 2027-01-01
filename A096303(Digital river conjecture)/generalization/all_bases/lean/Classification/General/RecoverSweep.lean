import Classification.General.RecoverClock
import Classification.General.RecoverLarge

/-!
Checked intervals cover each small order without trusting the partition
chosen by the generator. In a phase-sensitive interval use the phase at
the beginning of the extended clock range, possibly before the actual
loss. -/
namespace Classification.General.RecoverEval

open Recover

structure Fits (r : Obstruction.Row) (a : Int) (E R first depth : Nat) (J : Job) : Prop where
  base : J.b = r.b
  key : J.x = r.x
  period : J.ell = r.ell
  price : J.a = a
  horizon : J.E = E
  delay : J.R = R
  order : J.first = first
  cutoff : J.depth = depth

variable {r : Obstruction.Row} {a : Int} {E R k W t i first depth : Nat}
  {v : Nat → Int} {J : Job}

theorem contains {lo : Nat} {parts : List Segment} (ok : sweep J lo parts = true)
    (lower : lo ≤ k) (upper : (J.b-1)*k < J.b^J.depth) :
    ∃ s, ∃ y : Segment, s ≤ k ∧ k ≤ y.last ∧ interval J s y = true := by
  induction parts generalizing lo with
  | nil =>
    rw [sweep,decide_eq_true_eq] at ok
    have := Nat.mul_le_mul_left (J.b-1) lower
    omega
  | cons seg rest ih =>
    rw [sweep,Bool.and_eq_true] at ok
    by_cases inCell : k ≤ seg.last
    · exact ⟨lo,seg,lower,inCell,ok.1⟩
    exact ih ok.2 (by omega)

theorem representative (hr : r ∈ Obstruction.rows) (fit : Fits r a E R first depth J)
    (i j : Nat) : Represents r true (2^((i+j)%J.ell)*J.x%(J.b-1)) i j := by
  intro _
  rw [fit.period,fit.key,fit.base,return_mod (Obstruction.row_period hr).hit,
    Int.ofNat_emod,Int.emod_emod]
  rfl

theorem small_order (hr : r ∈ Obstruction.rows) (fit : Fits r a E R first depth J)
    (ok : checked J = true)
    (large : first ≤ k) (early : (r.b-1)*k < r.b^depth)
    (room : r.b^5 ≤ W) (within : W ≤ t+((r.b-1)*k+E))
    (proc : Process r a ((r.b-1)*k) W t i R v) :
    ∃ j, W ≤ j ∧ j ≤ W+R ∧ v j < 0 := by
  apply Classical.byContradiction
  intro no
  have live (j : Nat) (l : W ≤ j) (u : j ≤ W+R) : 0 ≤ v j :=
    Int.le_of_not_gt fun bad => no ⟨j,l,u,bad⟩
  obtain ⟨bounds,good⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_,_,space⟩ := of_decide_eq_true bounds
  rw [fit.delay,fit.base] at space
  obtain ⟨lo,s,l,u,pass⟩ := contains good (by rwa [fit.order] : J.first ≤ k)
    (by rwa [fit.base,fit.cutoff])
  obtain ⟨len,check⟩ := Bool.and_eq_true_iff.mp pass
  have length := (of_decide_eq_true len).2
  rw [fit.base] at length
  have low := Nat.mul_le_mul_left (r.b-1) l
  have high := Nat.mul_le_mul_left (r.b-1) u
  let n := (r.b-1)*s.last+J.E
  let j := W-n
  have clock : j+((r.b-1)*s.last+J.E)=W := Nat.sub_add_cancel (by unfold n; omega)
  have start : j ≤ t := by rw [fit.horizon] at clock; omega
  have hb := (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1).1
  rw [fit.base] at hb
  split at check
  · have valid := List.all_eq_true.mp check ((i+j)%J.ell)
      (List.mem_range.mpr (Nat.mod_lt _ (by rw [fit.period]; exact (Obstruction.row_period hr).pos)))
    exact trial_sound proc hb space low high length fit.base fit.price fit.delay live
      clock start (representative hr fit i j) valid
  exact trial_sound proc hb space low high length fit.base fit.price fit.delay live
    clock start (fun h => (Bool.false_ne_true h).elim) check

/-- The interface between the two independent finite and unbounded
calculations. No hypothesis concerns a physical digital river. -/
theorem combine (hr : r ∈ Obstruction.rows) (fit : Fits r a E R first depth J)
    (ok : checked J = true) (lower : -↑(r.b/4 : Nat) ≤ a) (upper : a ≤ 2)
    (allowance : E ≤ r.b^3) (delay : r.b ≤ R) (high : 6 ≤ first)
    (level : height r.b ≤ depth)
    (estimate : ∀ K ≥ r.b^depth, RevBlock.Estimate r a E K) : Law r a E R first := by
  intro k W t i η x large div nd before late shift pos above inside fall normal rule
  have hb := (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1).1
  rw [fit.base] at hb
  have rmax := (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1).2.1
  rw [fit.delay,fit.base] at rmax
  have run : Run r a E R k W t i η x :=
    ⟨⟨hb,by omega,div,nd⟩,lower,upper,allowance,rmax,before,late,
      shift,pos,above,inside,fall,normal,rule⟩
  have out : ∃ j, W ≤ j ∧ j ≤ W+R ∧ deficit W η x j < 0 := by
    by_cases small : (r.b-1)*k < r.b^depth
    · have fitW := Nat.le_trans
        (Nat.pow_le_pow_right (by omega : 0 < r.b) (by omega : 5 ≤ k)) run.pivot.wide
      exact small_order hr fit ok large small fitW late run.process
    have deep := Nat.le_trans (Nat.pow_le_pow_right (by omega : 0 < r.b) level)
      (by omega : r.b^depth ≤ (r.b-1)*k)
    exact run.process.large hb lower late delay deep (estimate _ (by omega))
  obtain ⟨s,left,right,good⟩ := out
  refine ⟨s,left,right,by unfold deficit at good; omega,?_⟩
  exact fun j l u => run.nonneg l (by omega)

end Classification.General.RecoverEval

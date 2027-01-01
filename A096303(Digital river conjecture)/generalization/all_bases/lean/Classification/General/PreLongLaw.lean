import Classification.General.PreLongDecision

/-! LastReset §3. Select the chronologically last crossing and
retain the whole linear bound after its reset. -/
namespace Classification.General.PreLong

open Physical.Pre
variable {b H k K g L n i s t u v P : Nat} {c A p : Int} {allow : Int → Prop}
    {x : Nat → Nat} {X : Nat → Nat → Nat}

namespace Plan
variable (plan : Plan b H g K c allow) (run : Run b H g L n c allow X)
include plan run

theorem entry (hi : 2 ≤ i) (cap : i ≤ n) : X i 0 ≤ budget b i*b^H := by
  have last := run.last
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases eq : i+1 = 2
    · rw [eq]
      exact plan.input2 run
    have size : 2 ≤ i := by omega
    have ok := plan.decision size (by omega) (run.word i (by omega)) run.top
      (ih size (by omega))
    rw [run.join i cap]
    rcases ok with ⟨t,mark⟩|⟨_,bound⟩
    · exact plan.carry (by omega) (by omega) mark
    exact bound

theorem last_mark (hi : 2 ≤ i) (cap : i ≤ n) :
    ∃ j t, 2 ≤ j ∧ j ≤ i ∧ Mark b H g K j c (X j) t ∧
      ∀ r, j < r → r ≤ i → ∀ s ≤ b^H, X r s < pivotHeight b H := by
  have final := run.last
  induction i with
  | zero => omega
  | succ i ih =>
    have out := plan.decision hi (by omega) (run.word (i+1) cap) run.top
      (plan.entry run hi cap)
    rcases out with ⟨t,mark⟩|⟨under,_⟩
    · exact ⟨i+1,t,hi,Nat.le_refl _,mark,fun _ h h' => by omega⟩
    by_cases base : i+1 = 2
    · obtain ⟨t,_,time,hit⟩ := plan.force_word (Nat.le_of_eq base) (run.word (i+1) cap)
        (run.live (i+1) cap)
      have le := Nat.le_trans time (Nat.le_of_lt (plan.stop _))
      exact False.elim (Nat.not_le_of_gt (under t le) hit)
    obtain ⟨j,t,left,right,mark,later⟩ := ih (by omega) (by omega)
    refine ⟨j,t,left,by omega,mark,?_⟩
    intro r hr hr'
    by_cases same : r = i+1
    · subst r
      exact under
    exact later r hr (by omega)

theorem last : ∃ d s, Last b H g n (constant b K) c X d s := by
  obtain ⟨j,s,hj,fit,mark,rest⟩ := plan.last_mark run run.first (Nat.le_refl _)
  obtain ⟨d,eq⟩ := Nat.le.dest hj
  rw [Nat.add_comm] at eq
  subst j
  have late := mark.late
  have soon := mark.soon
  rw [delay,show span g c+4-(d+2)=span g c+2-d by omega] at late
  rw [limit,show b-1-(d+2)=b-3-d by omega] at soon
  refine ⟨d,s,⟨fit,late,soon,mark.hit,mark.bound,?_,rest⟩⟩
  intro t ht ht'
  obtain ⟨bound,small⟩ := mark.post t ht ht'
  have := plan.room.fit.2.1
  exact ⟨by omega,small⟩

end Plan

theorem law (src : PreShort.Input b g K c allow) : Law b g c allow := by
  obtain ⟨N,all⟩ := plans src
  exact ⟨constant b K,N,fun H hH _ _ _ run => (all H hH).last run⟩

end Classification.General.PreLong

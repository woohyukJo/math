import Classification.General.PreTagList
import Classification.General.PreZeroLaunch

/-! A zero-lead mark at tag p+1 is a launch whose last input
has phase p. Reading that phase uses the checked period, including
when the digit modulus is even. -/
namespace Classification.General.PreTag
open Matched PreTerminal PreTail

variable {R₀ : Nat}
variable {r : Obstruction.Row} {k h L U N i p a : Nat} {d : Int}
    {c : Mark} {P : Mark → Prop}

theorem launch (hr : Tower r R₀)
    (stage : Stage r.b a d (Group r i) L U k)
    (present : Record r.b a (Group r i) L U k c) (zero : Zero c)
    (target : stamp r.b a c=label r (p+1)) :
    ∃ lo x, Launch r a p k lo x := by
  have hb := stage.hb
  obtain ⟨_,lo,t,x,_,small,path,⟨j,_,rfl⟩,phase,event⟩ := present
  obtain ⟨lead,miss⟩ := zero
  have endtime := event.clock
  rw [lead,Nat.add_zero] at endtime
  subst t
  have high := event.value
  rw [miss,Nat.add_zero,Nat.pow_succ'] at high
  have input : x lo < r.b^k := by
    have floor := stage.floor
    rw [Nat.pow_succ',Nat.mul_assoc] at floor
    have entryNext := entry_mono r.b L (by omega : k ≤ k+1)
    apply Nat.lt_of_mul_lt_mul_left (a:=r.b)
    have le := Nat.mul_le_mul_left r.b (by omega :
      x lo ≤ PreTerminal.gap r.b U (k+2)+entry r.b L (k+1))
    omega
  have less : lo < r.b^k := by
    have := event.ord
    have := Nat.le_mul_of_pos_left (r.b^k) (by omega : 0 < r.b)
    by_cases eq : lo=r.b^k
    · rw [eq] at input
      omega
    omega
  refine ⟨lo,fun u => ↑(x u),event.ord,by omega,?_,?_,?_,?_,?_⟩
  · intro u l e
    have := event.below u l e
    rw [Nat.pow_succ'] at this
    exact Int.ofNat_lt.mpr this
  · intro u l e _
    exact path u l e
  · intro u _ _ neg
    omega
  · dsimp only
    omega
  have atEnd := atCut (c:=c) hb event.clock (by rw [miss,Nat.add_zero]; exact high)
    (phase _ event.ord (Nat.le_refl _))
  rw [roll_value] at atEnd
  rw [phase_zero_of_cycle hr.toCycleData,normal_iff.mp (phase (r.b^k-1) (by omega) (by omega))]
  change label r (r.b^k-1+j)=label r p
  apply cancel_tower (n:=1) hr
  rw [roll_label,roll_label,show 1+(r.b^k-1+j)=r.b^k+j by omega,Nat.add_comm 1 p]
  exact atEnd.symm.trans target

/-- This is Physical.Pre.LastList with its definition unfolded. -/
theorem Fixed.lastList (fixed : Fixed r.b a (Group r i) L U N P)
    (hr : Tower r R₀) (all : ∀ k ≥ h, Stage r.b a d (Group r i) L U k)
    (full : Full r i a P) : ∀ p, prev r i p → Frequent r a p := by
  intro p jp s
  obtain ⟨c,⟨pc,tag⟩,zero⟩ := full (p+1) jp.2
  exact ⟨s+N+h,by omega,launch hr (all (s+N+h) (by omega))
    ((fixed.same _ (by omega) c).mp pc) zero tag⟩

theorem Fixed.failed (fixed : Fixed r.b a (Group r i) L U N P)
    (hr : Tower r R₀) (all : ∀ k ≥ h, Stage r.b a d (Group r i) L U k)
    (nonempty : ∃ c, P c) (failure : ¬ ∀ p, prev r i p → Frequent r a p) :
    ¬ Full r i a P ∧ ∃ c, P c ∧ ¬ Zero c := by
  have absent : ¬ Full r i a P := fun full => failure (fixed.lastList hr all full)
  refine ⟨absent,?_⟩
  by_cases some : ∃ c, P c ∧ ¬ Zero c
  · exact some
  apply False.elim
  apply absent
  intro j hj
  obtain ⟨c,fib⟩ := fixed.allTags hr nonempty hj
  exact ⟨c,fib,Classical.byContradiction (fun bad => some ⟨c,fib.1,bad⟩)⟩

end Classification.General.PreTag

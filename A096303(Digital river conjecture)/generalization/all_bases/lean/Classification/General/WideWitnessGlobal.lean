import Classification.General.WideWitnessLocal

/-! Concatenate the two-digit words without imposing a common
period on the absolute clock. The phase index at the next boundary
is exactly the index advanced by the cell width. -/
namespace Classification.General.WideWitness

variable {J : Job} {b i q p t : Nat}

def Job.track (J : Job) (p t : Nat) : Int :=
  let i := t%B J.b
  (↑(t-i : Nat) : Int)+J.localAt (t-i+p) i

theorem split (hb : 2 ≤ b) (t : Nat) : ∃ q i, i < B b ∧ t=q*B b+i := by
  have wide := Int.ofNat_pos.mp (pos hb)
  exact ⟨t/B b,t%B b,Nat.mod_lt _ wide,by rw [Nat.mul_comm,Nat.div_add_mod]⟩

theorem track_eq (J : Job) (p q : Nat) (small : i < B J.b) :
    J.track p (q*B J.b+i) = ↑(q*B J.b : Nat)+J.localAt (q*B J.b+p) i := by
  have eq : (q*B J.b+i)%B J.b=i := by rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt small]
  simp only [Job.track,eq,Nat.add_sub_cancel]

variable (h : GoodJob J)
include h

theorem GoodJob.boundary (p q : Nat) :
    J.track p (q*B J.b) = ↑(q*B J.b : Nat)+J.origin (q*B J.b+p) := by
  simpa only [Nat.add_zero,start_eq] using track_eq J p q (Int.ofNat_pos.mp (pos h.base))

theorem GoodJob.advance (p q : Nat) (small : i < B J.b) :
    J.track p (q*B J.b+i+1) ≤ ↑(q*B J.b : Nat)+J.localAt (q*B J.b+p) (i+1) := by
  by_cases last : i+1=B J.b
  · have edge := (h.shape (q*B J.b+p)).1
    rw [Nat.add_assoc,last,← Nat.succ_mul,h.boundary,Nat.succ_mul,
      show q*B J.b+B J.b+p = q*B J.b+p+B J.b by omega]
    omega
  rw [Nat.add_assoc,track_eq _ _ _ (by omega : i+1 < B J.b)]
  exact Int.le_refl _

theorem GoodJob.bounds (p t : Nat) :
    (t:Int) - ↑(9*B J.b : Nat) ≤ J.track p t ∧
      J.track p t + ↑(22*J.b : Nat) ≤ (t:Int)+↑(B J.b) := by
  obtain ⟨q,i,small,rfl⟩ := split h.base t
  have input := of_decide_eq_true ((h.shape (q*B J.b+p)).2 i small)
  rw [track_eq _ _ _ small]
  omega

theorem GoodJob.gain (p t : Nat) :
    J.track p (t+1) ≤ J.track p t+↑(3*J.b : Nat) := by
  obtain ⟨q,i,small,rfl⟩ := split h.base t
  have step := h.advance p q small
  have := h.step_gain (q*B J.b+p) small
  rw [track_eq _ _ _ small]
  omega

theorem GoodJob.phase (p t : Nat) :
    Chart.Normal J.b (J.A-1) ⟨t,J.track p t⟩ ↑(2^p*J.x : Nat) := by
  obtain ⟨q,i,small,rfl⟩ := split h.base t
  have eq := h.aligned (q*B J.b+p) (Nat.le_of_lt small)
  rw [show i+(q*B J.b+p)=q*B J.b+i+p by omega,Nat.pow_add,Nat.mul_assoc,
    Int.ofNat_mul (2^(q*B J.b+i)),Int.natCast_pow,Int.ofNat_two] at eq
  rw [Chart.Normal,track_eq _ _ _ small,← eq]
  congr 1
  unfold Chart.phase WideWitness.phase
  dsimp only
  omega

theorem GoodJob.move (p t : Nat) (live : 0 ≤ J.track p t) :
    J.track p (t+1) ≤ Chart.positive J.b (J.A-1) t (J.track p t).toNat := by
  obtain ⟨q,i,small,rfl⟩ := split h.base t
  have step := h.advance p q small
  rw [track_eq _ _ _ small] at live ⊢
  have short := (of_decide_eq_true ((h.shape (q*B J.b+p)).2 i small)).2.2
  have space := lower_prefix h.base short live
  have clock : digits J.b (q*B J.b+i) = digits J.b q+digits J.b i :=
    digits_prefix h.base q 2 i small
  apply Int.le_trans step
  rw [next_eq]
  apply Int.le_trans (Int.add_le_add_left (next_le h.base _ _ _) _)
  rw [raw,digit_eq h.base small,Chart.positive,clock]
  omega

theorem GoodJob.track_good (p : Nat) :
    WideTrack.Good J.b J.A ↑(2^p*J.x : Nat) (J.track p) := by
  refine ⟨fun t => (h.bounds p t).1,fun t => (h.bounds p t).2,h.gain p,
    h.phase p,h.move p,?_⟩
  intro t div
  obtain ⟨q,eq⟩ := div
  rw [Nat.mul_comm] at eq
  change t=q*B J.b at eq
  rw [eq,h.boundary]
  have start : WideTrack.endDebt J.b (q*B J.b)
      (↑(q*B J.b : Nat)+J.origin (q*B J.b+p)) = debt J.b (J.origin (q*B J.b+p)) := by
    unfold WideTrack.endDebt debt B
    omega
  rw [start]
  exact h.finish _

end Classification.General.WideWitness

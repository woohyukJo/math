import Classification.General.WordRepeat
import Classification.General.ExitApply

/-! Normalized labels agree even when the signed lower word starts
negative or is clipped at an intermediate input. -/
namespace Classification.General.LowerWord
open ExitEval

variable {J : Job} {r : Obstruction.Row} {b t i s g η : Nat} {X Y A p x y : Int}

theorem normal_next (prev : Chart.Normal b A ⟨t,X⟩ p)
    (step : (↑(b-1 : Nat) : Int) ∣ Y-2*X-A+t) :
    Chart.Normal b A ⟨t+1,Y⟩ p := by
  have eq : Chart.phase A ⟨t+1,Y⟩ % ↑(b-1) =
      (2*Chart.phase A ⟨t,X⟩)%↑(b-1) := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    rw [show Chart.phase A ⟨t+1,Y⟩ - 2*Chart.phase A ⟨t,X⟩ =
        Y-2*X-A+t by simp only [Chart.phase]; omega]
    exact Int.emod_eq_zero_of_dvd step
  unfold Chart.Normal at prev ⊢
  rw [eq,Int.mul_emod,prev,← Int.mul_emod]
  dsimp only
  rw [Int.pow_succ,Int.mul_comm _ 2,Int.mul_assoc]

theorem positive_next (hb : 2 ≤ b) (prev : Chart.Normal b A ⟨t,x⟩ p)
    (pos : 0 ≤ x) (move : y = Chart.positive b A t x.toNat) :
    Chart.Normal b A ⟨t+1,y⟩ p := by
  apply normal_next prev
  rw [show y-2*x-A+t = ((digits b x.toNat : Int)-x.toNat) - ((digits b t : Int)-t) by
    unfold Chart.positive at move; omega]
  exact Int.dvd_sub (digit_dvd hb x.toNat) (digit_dvd hb t)

theorem Edge.normal (edge : Edge J t X Y) (mem : J ∈ roster)
    (prev : Chart.Normal J.b J.a ⟨t,X⟩ p) : Chart.Normal J.b J.a ⟨t+1,Y⟩ p := by
  apply normal_next prev
  have hb := base mem
  obtain ⟨U,j,v,w,_,eq,xEq,yEq,step,_⟩ := edge
  have live := step.live
  let u := J.b^4-1-j
  rw [show Y-2*X-J.a+t = ((digits J.b u : Int)-u) -
      ((w:Int)+J.a+digits J.b u-2*v) by unfold height at *; unfold u; omega]
  exact Int.dvd_sub (digit_dvd (by omega) u) step.progression

theorem phase_diff (a : Chart.Normal b (A+η) ⟨t,x⟩ p)
    (c : Chart.Normal b A ⟨t,X⟩ p) :
    (↑(b-1 : Nat) : Int) ∣ (x+η)-X := by
  apply Int.dvd_of_emod_eq_zero
  rw [show x+η-X=Chart.phase (A+η) ⟨t,x⟩-Chart.phase A ⟨t,X⟩ by
    simp only [Chart.phase]; omega,← Int.emod_eq_emod_iff_emod_sub_eq_zero]
  exact a.trans c.symm

theorem loss (hb : 2 ≤ b) (a : Chart.Normal b (A+η) ⟨t,x⟩ p)
    (c : Chart.Normal b A ⟨t,X⟩ p) (miss : x+η < X) : x+η+↑(b-1 : Nat) ≤ X := by
  obtain ⟨k,hk⟩ := phase_diff a c
  have pos : 0 < (↑(b-1 : Nat) : Int) := by omega
  have neg : k < 0 := by
    by_cases bad : 0 ≤ k
    · have := Int.mul_nonneg (Int.le_of_lt pos) bad
      omega
    omega
  have le := Int.mul_le_mul_of_nonneg_left (by omega : k ≤ -1) (Int.le_of_lt pos)
  rw [Int.mul_neg,Int.mul_one] at le
  omega

theorem initial_phase (mem : J ∈ roster) (hr : r ∈ Obstruction.rows)
    (use : usable r g A J = true) (start : i%r.groups=g) :
    Chart.Normal J.b J.a ⟨0,entryAt J i 0⟩ ↑(2^i*r.x : Nat) := by
  obtain ⟨bEq,xEq,ellEq,groups,gEq,_⟩ := of_decide_eq_true use
  obtain ⟨pos,div,_⟩ := spacing mem
  have idx : i%J.ell%J.groups=J.g := by rw [Nat.mod_mod_of_dvd _ div,groups,gEq,start]
  have norm := (initial_bounds mem (Nat.mod_lt i pos) idx).2.2.2
  simp only [Job.aligned,bEq,xEq,ellEq] at norm
  rw [← Int.ofNat_emod,return_mod (Obstruction.row_period hr).hit,Int.ofNat_emod] at norm
  simpa only [Chart.Normal,Chart.phase,entryAt,atIndex,Nat.zero_add,Int.ofNat_zero,
    Int.zero_add,Int.sub_zero,Int.pow_zero,Int.one_mul,bEq,ellEq] using norm

theorem sequence_phase {f : Nat → Int} (mem : J ∈ roster)
    (init : Chart.Normal J.b J.a ⟨0,X⟩ p) (eq : (↑(J.b-1 : Nat) : Int) ∣ X-f 0)
    (path : ∀ t, 0 ≤ t → t < s → Edge J t (f t) (f (t+1))) :
    ∀ t ≤ s, Chart.Normal J.b J.a ⟨t,f t⟩ p := by
  intro j le
  induction j with
  | zero =>
    unfold Chart.Normal at init ⊢
    rw [← init]
    symm
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    rw [show Chart.phase J.a ⟨0,X⟩-Chart.phase J.a ⟨0,f 0⟩ = X-f 0 by
      simp only [Chart.phase]; omega]
    exact Int.emod_eq_zero_of_dvd eq
  | succ j ih => exact (path j (Nat.zero_le _) le).normal mem (ih (by omega))

end Classification.General.LowerWord

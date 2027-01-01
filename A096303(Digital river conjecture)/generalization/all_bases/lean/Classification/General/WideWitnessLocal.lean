import Classification.General.WideWitnessDigits
import Classification.General.WideTrack

/-! Each verified cell starts on a specified phase. Its signed
update advances that phase, even when a height is clipped. The last
output may be lowered to the next proposed boundary value. -/
namespace Classification.General.WideWitness

variable {b i e n p : Nat} {A target y : Int} {J : Job}

def phase (A : Int) (i : Nat) (y : Int) := y-i+(A-1)-1

theorem next_le (hb : 2 ≤ b) (A : Int) (i : Nat) (y : Int) :
    next b A i y ≤ raw b A i y := by
  simp only [next]
  split
  · exact Int.le_refl _
  exact clip_le hb _ _

theorem next_mod (b : Nat) (A : Int) (i : Nat) (y : Int) :
    next b A i y%↑(b-1) = raw b A i y%↑(b-1) := by
  simp only [next]
  split
  · rfl
  exact clip_mod _ _ _

theorem next_phase (hb : 2 ≤ b) (lt : i < B b) :
    phase A (i+1) (next b A i y)%↑(b-1) = (2*phase A i y)%↑(b-1) := by
  have state := signed_mod hb y
  have clock := ExitEval.digit_dvd hb i
  have clip := Int.dvd_of_emod_eq_zero
    (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (next_mod b A i y))
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  apply Int.emod_eq_zero_of_dvd
  rw [show phase A (i+1) (next b A i y)-2*phase A i y =
    (next b A i y-raw b A i y)+((signed b y-y)-((digits b i : Int)-i)) by
    rw [phase,phase,raw,digit_eq hb lt]; omega]
  exact Int.dvd_add clip (Int.dvd_sub state clock)

def Job.localAt (J : Job) (p : Nat) : Nat → Int :=
  Nat.rec (J.origin p) (next J.b J.A)

theorem start_eq (J : Job) (p : Nat) : J.localAt p 0 = J.origin p := rfl

theorem next_eq (J : Job) (p i : Nat) :
    J.localAt p (i+1) = next J.b J.A i (J.localAt p i) := rfl

theorem run_sound (pass : run J.b J.A target n i (J.localAt p i) = true) :
    target ≤ J.localAt p (i+n) ∧ ∀ t, i ≤ t → t < i+n → valid J.b t (J.localAt p t) = true := by
  induction n generalizing i with
  | zero =>
    rw [run,decide_eq_true_eq] at pass
    exact ⟨pass,by intros; omega⟩
  | succ n ih =>
    rw [run] at pass
    split at pass
    · rename_i ok
      obtain ⟨last,rest⟩ := ih (i:=i+1) pass
      rw [show i+n.succ=i+1+n by omega]
      refine ⟨last,?_⟩
      intro t l u
      by_cases same : i=t
      · rwa [← same]
      exact rest _ (by omega) u
    exact (Bool.false_ne_true pass).elim

structure GoodJob (J : Job) : Prop where
  base : 2 ≤ J.b
  upper : J.A ≤ ↑J.b
  positive : 0 < J.ell
  cycle : 2^J.ell*J.x%(J.b-1)=J.x%(J.b-1)
  pass : test J = true

theorem origin_mod (J : Job) (p : Nat) : J.origin (p%J.ell) = J.origin p := by
  rw [Job.origin,Nat.mod_mod,Job.origin]

variable (h : GoodJob J)
include h

theorem GoodJob.phase_test (p : Nat) : phaseTest J p = true := by
  have ok := List.all_eq_true.mp h.pass (p%J.ell) (List.mem_range.mpr (Nat.mod_lt _ h.positive))
  simp only [phaseTest,origin_mod,show J.origin (p%J.ell+B J.b) = J.origin (p+B J.b) by
    rw [Job.origin,Job.origin,Nat.mod_add_mod],← Int.ofNat_emod,return_mod h.cycle] at ok ⊢
  exact ok

theorem GoodJob.shape (p : Nat) :
    ↑(B J.b)+J.origin (p+B J.b) ≤ J.localAt p (B J.b) ∧
    ∀ i < B J.b, valid J.b i (J.localAt p i) = true := by
  have run := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (h.phase_test p)).1).2
  have ctl := run_sound (J:=J) (p:=p) (i:=0) run
  rw [Nat.zero_add] at ctl
  exact ⟨ctl.1,fun i hi => ctl.2 i (Nat.zero_le _) hi⟩

theorem GoodJob.aligned (p : Nat) (lt : i ≤ B J.b) :
    phase J.A i (J.localAt p i)%↑(J.b-1) = ↑(2^(i+p)*J.x : Nat)%↑(J.b-1) := by
  induction i with
  | zero =>
    rw [start_eq,Nat.zero_add,phase,Int.ofNat_zero,Int.sub_zero]
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (h.phase_test p)).1).1
  | succ i ih =>
    rw [next_eq,next_phase h.base lt,Int.mul_emod,ih (by omega),← Int.mul_emod,
      show i+1+p=i+p+1 by omega,Nat.pow_succ',Nat.mul_assoc,Int.ofNat_mul 2,Int.ofNat_two]

theorem GoodJob.step_gain (p : Nat) (lt : i < B J.b) :
    J.localAt p (i+1) ≤ J.localAt p i + ↑(3*J.b : Nat) := by
  have small := (of_decide_eq_true ((h.shape p).2 _ lt)).2.2
  have := signed_cap h.base small
  have := h.upper
  rw [next_eq]
  apply Int.le_trans (next_le h.base _ _ _)
  unfold raw
  omega

theorem GoodJob.finish (p : Nat) :
    ExitEval.wins J.b J.A 0 (6*B J.b) (debt J.b (J.origin p)) = true :=
  (Bool.and_eq_true_iff.mp (h.phase_test p)).2

end Classification.General.WideWitness

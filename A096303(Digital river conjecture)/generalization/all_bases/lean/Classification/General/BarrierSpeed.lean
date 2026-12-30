import Classification.General.BarrierCarry
import Classification.General.CarryRecovery

/-!
One four-row barrier for all bases at least eleven. The trajectory may
have arbitrary upward slack. Even a putative first negative output is
accounted for in the proof.
-/
namespace Classification.General.Barrier

open Reverse

variable {b B i k T h q s S L : Nat} {x : Nat → Int}

def Lower (b B S L : Nat) (x : Nat → Int) (i : Nat) :=
  ∀ t, i ≤ t → t ≤ L → 0 ≤ x t → x t < (S : Int) →
    x t + digits b (x t).toNat + B - digits b t ≤ x (t+1)

def Safe (b B : Nat) (x : Nat → Int) (i : Nat) :=
  (↑(b*i : Nat) : Int) + ↑(b-B+4 : Nat) ≤ x i + 4*(b : Int)

def Reaches (S L : Nat) (x : Nat → Int) (i : Nat) :=
  ∃ t, i ≤ t ∧ t ≤ L+1 ∧ (S : Int) ≤ x t ∧
    ∀ r, i ≤ r → r < t → 0 ≤ x r ∧ x r < (S : Int)

theorem Reaches.prepend (done : Reaches S L x s)
    (before : ∀ t, i ≤ t → t < s → 0 ≤ x t ∧ x t < (S : Int))
    (le : i ≤ s) : Reaches S L x i := by
  obtain ⟨t,ht,last,hit,good⟩ := done
  refine ⟨t,by omega,last,hit,?_⟩
  intro r l u
  by_cases h : r < s
  · exact before _ l h
  exact good _ (by omega) u

theorem Lower.later (steps : Lower b B S L x i) (le : i ≤ s) :
    Lower b B S L x s := fun t ht => steps t (by omega)

def deficit (b T : Nat) (x : Nat → Int) (t : Nat) : Int := ↑(b*T : Nat)-1-x t

theorem Carry.repair (carry : Carry b k T) (hB : margin b ≤ B)
    (steps : Lower b B S L x i) (space : T+3 ≤ L)
    (start : i < T) (span : T-i ≤ b^(k-1)) (under : b*T < S)
    (loss : ↑(b*T : Nat)-1-x (i+1) < ↑((b-1)*k)) :
    Repair b B k (i+1) T (deficit b T x) := by
  let v := deficit b T x
  have move (t) (hi : i ≤ t) (lo : t ≤ L) (low : 0 ≤ v t) (small : v t < ↑(b^k : Nat)) :
      (v t).toNat = b*T-1-(x t).toNat ∧ (x t).toNat < b*T ∧
      ((↑(x t).toNat : Int)+digits b (x t).toNat+B-digits b t ≤ x (t+1)) := by
    have := carry.large
    unfold v deficit at low small
    have st := steps t hi lo (by omega) (by omega)
    unfold v deficit
    omega
  refine ⟨carry.base,carry.order,hB,start,Int.le_of_lt loss,?_,?_⟩
  · intro t lo hi positive small
    obtain ⟨eq,lt,go⟩ := move t (by omega) (by omega) positive small
    change 0 ≤ v t at positive
    change v t < ↑(b^k : Nat) at small
    have charge := carry.before eq lt (by omega) (by omega : 1 ≤ T-t) (by omega)
      (by omega) go
    rw [show T-t-1=T-1-t by omega] at charge
    change v (t+1) ≤ v t + digits b (v t).toNat - ↑(b-1 : Nat) - B - digits b (T-1-t)
    change v (t+1) ≤ _ at charge
    omega
  · intro j hj positive small
    obtain ⟨eq,lt,go⟩ := move (T+j) (by omega) (by omega) positive small
    change 0 ≤ v (T+j) at positive
    change v (T+j) < ↑(b^k : Nat) at small
    have charge := carry.after eq lt (by omega) hj go
    change v (T+j+1) ≤ v (T+j) + digits b (v (T+j)).toNat - ↑((b-1)*k) + 1 - B + digits b j
    change v (T+j+1) ≤ _ at charge
    omega

/-- From a safe point below the target one can always reach a later
safe point by the deadline. Between checkpoints no state is negative
and there is no earlier hit. -/
theorem advance (hb : 11 ≤ b) (hB : margin b ≤ B)
    (hq : 1 ≤ q) (hqb : q < b) (early : i < q*b^(h-1))
    (positive : 0 ≤ x i) (small : x i < ↑(q*b^h : Nat)) (safe : Safe b B x i)
    (steps : Lower b B (q*b^h) (q*b^(h-1)) x i) :
    ∃ t, i < t ∧ t ≤ q*b^(h-1) ∧ 0 ≤ x t ∧ Safe b B x t ∧
      ∀ r, i ≤ r → r < t → 0 ≤ x r ∧ x r < ↑(q*b^h : Nat) := by
  have step := steps i (Nat.le_refl _) (Nat.le_of_lt early) positive small
  have pay : 9 ≤ B := by unfold margin at hB; omega
  have cast : (↑(x i).toNat : Int) + digits b (x i).toNat + B - digits b i ≤ x (i+1) := by
    omega
  by_cases next : Safe b B x (i+1)
  · refine ⟨i+1,by omega,early,?_,next,?_⟩
    · by_cases big : 4 ≤ i+1
      · have le := Nat.mul_le_mul_left b big
        rw [Nat.mul_comm b 4] at le
        unfold Safe at next
        omega
      rw [digits_small (by omega : 2 ≤ b) i (by omega)] at step
      omega
    · intro r first last
      rw [show r=i by omega]
      exact ⟨positive,small⟩
  have above : b*i ≤ (x i).toNat := by
    apply Nat.le_of_not_gt
    intro below
    exact next (preserve_below hb hB below (by unfold Safe at safe; omega) cast)
  obtain ⟨k,T,carry,left,_,fit,prior,_,gap⟩ :=
    carry_of_loss hb hB above cast (Int.lt_of_not_ge next)
  have under : (x i).toNat < q*b^h := by omega
  have end' := carry.deadline_gap hq hqb prior under
  have before := (carry.target hq hqb prior under).2.1
  have ample : 3 ≤ b^(k-1) := by
    have order := carry.order
    have := pow_grows (by omega : 2 ≤ b) (k-1)
    omega
  have space : T+3 ≤ q*b^(h-1) := by omega
  obtain ⟨t,start,finish,restored,mid⟩ :=
    (carry.repair hB steps space left fit before gap).recover
  unfold deficit at restored mid
  refine ⟨t,start,by omega,by omega,?_,?_⟩
  · have le := Nat.mul_le_mul_left b finish
    rw [Nat.mul_add,Nat.mul_comm b 3] at le
    unfold Safe
    omega
  intro j low high
  rcases Nat.eq_or_lt_of_le low with eq|lt
  · rw [← eq]
    exact ⟨positive,small⟩
  have := mid j lt high
  have := carry.large
  omega

theorem final_step (hb : 11 ≤ b)
    (hq : 1 ≤ q) (hqb : q < b) (hh : 6 ≤ h)
    (time : i = q*b^(h-1)) (positive : 0 ≤ x i) (small : x i < ↑(q*b^h : Nat))
    (safe : Safe b B x i) (step : x i + digits b (x i).toNat+B-digits b i ≤ x (i+1)) :
    ↑(q*b^h : Nat) ≤ x (i+1) := by
  have hb2 : 2 ≤ b := by omega
  let v := q*b^h-1-(x i).toNat
  have target : b*i = q*b^h := by
    rw [time,Nat.mul_left_comm,← Nat.pow_succ',show (h-1).succ=h by omega]
  unfold Safe at safe
  have defv : v < b^2 := by
    have big := Nat.mul_le_mul_right b (by omega : 4 ≤ b)
    rw [Nat.pow_two]
    unfold v
    omega
  have upper := Nat.lt_of_lt_of_le defv
    (Nat.pow_le_pow_right (by omega : 0 < b) (by omega : 2 ≤ h))
  have digitsX := digits_before_boundary hb2 hq h v upper
  rw [show q*b^h-1-v=(x i).toNat by unfold v; omega,
    digits_small hb2 (q-1) (by omega)] at digitsX
  have digitsT : digits b i = q := by rw [time,digits_shift hb2,digits_small hb2 q hqb]
  have := digits_power_bound hb2 defv
  have := Nat.mul_le_mul_left (b-1) hh
  unfold v at *
  omega

/-- The uniform barrier applies to any start covered by it. -/
theorem speed_from_barrier (hb : 11 ≤ b) (hB : margin b ≤ B)
    (hq : 1 ≤ q) (hqb : q < b) (hh : 6 ≤ h)
    (init : i ≤ q*b^(h-1)) (start : 0 ≤ x i) (safe : Safe b B x i)
    (steps : Lower b B (q*b^h) (q*b^(h-1)) x i) :
    Reaches (q*b^h) (q*b^(h-1)) x i := by
  generalize rem : q*b^(h-1)-i = n
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
    by_cases hit : ↑(q*b^h : Nat) ≤ x i
    · exact ⟨i, Nat.le_refl _,by omega,hit,fun _ _ _ => by omega⟩
    have small := Int.lt_of_not_ge hit
    rcases Nat.eq_or_lt_of_le init with time | early
    · have out := final_step hb hq hqb hh time start small safe
        (steps i (Nat.le_refl _) init start small)
      refine ⟨i+1,by omega,by omega,out,?_⟩
      intro t ht ht'
      rw [show t=i by omega]
      exact ⟨start,small⟩
    obtain ⟨t,lt,last,good,again,prior⟩ := advance hb hB hq hqb early start small safe steps
    exact (ih (q*b^(h-1)-t) (by omega) last good again
      (steps.later (by omega)) rfl).prepend prior (by omega)

/-- SpeedB, part 1, and FiveSteps, part 1, with one margin. For
b ≥ 11 the order cutoff is explicitly six. -/
theorem speed (hb : 11 ≤ b) (hB : margin b ≤ B)
    (hq : 1 ≤ q) (hqb : q < b) (hh : 6 ≤ h)
    (init : i ≤ 2) (start : 0 ≤ x i)
    (steps : ∀ t, i ≤ t → t ≤ q*b^(h-1) → 0 ≤ x t → x t < ↑(q*b^h : Nat) →
      x t + digits b (x t).toNat+B-digits b t ≤ x (t+1)) :
    ∃ t, i ≤ t ∧ t ≤ q*b^(h-1)+1 ∧ ↑(q*b^h : Nat) ≤ x t ∧
      ∀ r, i ≤ r → r < t → 0 ≤ x r ∧ x r < ↑(q*b^h : Nat) := by
  have wide := pow_grows (by omega : 2 ≤ b) (h-1)
  have top := Nat.le_mul_of_pos_left (b^(h-1)) hq
  have low := Nat.mul_le_mul_left b init
  rw [Nat.mul_two] at low
  exact speed_from_barrier hb hB hq hqb hh (by omega) start
    (by unfold Safe; omega) steps

end Classification.General.Barrier

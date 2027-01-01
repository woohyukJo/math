import Classification.General.PreInner
import Classification.General.BarrierSpeed

/-!
An endpoint version of the speed-b barrier. If a carry is open at
the observation time, record its order and the space it needs before
the deadline. This improves the error to a constant at fixed distance
from a power clock.
-/
namespace Classification.General.PreInner

open Barrier Reverse

variable {b B i n T r s U t k : Nat} {x : Nat → Int} {A : Int}

private theorem carry_margin (hk : 6 ≤ k) :
    carryCap b k ≤ 3*((b-1)*k) := by
  have := Nat.mul_le_mul_left (b-1) hk
  unfold carryCap
  dsimp only
  split <;> omega

def Lag (b n t : Nat) (z : Int) : Prop :=
  ∃ k ≤ n, t+b^(k-1) ≤ b^(n-1)+3 ∧ 0 ≤ z ∧
    ↑(b*t : Nat) ≤ z + 4*(b : Int) + 3*↑((b-1)*k)

private theorem lag_full (hb : 11 ≤ b) (hB : margin b ≤ B)
    (start : i ≤ t) (finish : t ≤ b^(n-1)) (pos : 0 ≤ x i) (safe : Safe b B x i)
    (small : ∀ j, i ≤ j → j ≤ t → x j < ↑(b^n : Nat))
    (steps : Lower b B (b^n) (b^(n-1)) x i) :
    Lag b n t (x t) ∧ (b^(n-1)+3 < t+b → Safe b B x t) := by
  generalize rem : t-i = l
  induction l using Nat.strongRecOn generalizing i with
  | ind l ih =>
    by_cases final : i = t
    · subst i
      refine ⟨?_,fun _ => safe⟩
      unfold Safe at safe
      exact ⟨0,by omega,by simp; omega,pos,by rw [Nat.mul_zero]; omega⟩
    have early : i < b^(n-1) := by omega
    have now := small i (Nat.le_refl _) start
    have step := steps i (Nat.le_refl _) (by omega) pos now
    have cast : (↑(x i).toNat : Int)+digits b (x i).toNat+B-digits b i ≤ x (i+1) := by omega
    by_cases next : Safe b B x (i+1)
    · have good : 0 ≤ x (i+1) := by
        by_cases big : 4 ≤ i+1
        · have le := Nat.mul_le_mul_left b big
          rw [Nat.mul_comm b 4] at le
          unfold Safe at next
          omega
        have pay : 9 ≤ B := by unfold margin at hB; omega
        rw [digits_small (by omega : 2 ≤ b) i (by omega)] at step
        omega
      exact ih (t-(i+1)) (by omega) (by omega : i+1 ≤ t) good next
        (fun j h e => small j (by omega) e) (steps.later (by omega)) rfl
    have above : b*i ≤ (x i).toNat := by
      apply Nat.le_of_not_gt
      intro below
      exact next (preserve_below hb hB below (by unfold Safe at safe; omega) cast)
    obtain ⟨k,T,carry,left,_,fit,prior,_,gap⟩ :=
      carry_of_loss hb hB above cast (Int.lt_of_not_ge next)
    have under : (x i).toNat < 1*b^n := by rw [Nat.one_mul]; omega
    have room := carry.deadline_gap (by decide : 1 ≤ 1) (by omega) prior under
    obtain ⟨order,before,_⟩ := carry.target (by decide : 1 ≤ 1) (by omega) prior under
    rw [Nat.one_mul] at room before
    have co := carry.order
    have ample := pow_grows (by omega : 2 ≤ b) (k-1)
    have R := carry.repair hB steps (by omega) left fit before gap
    obtain ⟨j,low,high,restored,mid⟩ := R.recover
    by_cases done : j ≤ t
    · have ready : Safe b B x j := by
        have pay : 9 ≤ B := by unfold margin at hB; omega
        have le := Nat.mul_le_mul_left b high
        rw [Nat.mul_add,Nat.mul_comm b 3] at le
        unfold deficit at restored
        unfold Safe
        omega
      have good : 0 ≤ x j := by unfold deficit at restored; omega
      exact ih (t-j) (by omega) done good ready
        (fun r h e => small r (by omega) e) (steps.later (by omega)) rfl
    have beforeReturn (r : Nat) (hr : i+1 ≤ r) (hr' : r < t) :
        0 ≤ deficit b T x r := (mid r hr (by omega)).1
    have debt : deficit b T x t ≤ ↑(carryCap b k) := by
      by_cases soon : t ≤ T
      · exact R.control (by omega) soon beforeReturn
      have e := R.three (by omega : t-T ≤ 3) (by
        rw [Nat.add_sub_of_le (by omega : T ≤ t)]
        exact beforeReturn)
      rw [Nat.add_sub_of_le (by omega : T ≤ t)] at e
      have nn : 0 ≤ (↑(t-T : Nat) : Int)*(↑(carryCap b k)+1) := Int.mul_nonneg (by omega) (by omega)
      omega
    have le := Nat.mul_le_mul_left b (by omega : t ≤ T+3)
    rw [Nat.mul_add,Nat.mul_comm b 3] at le
    have cap := carry_margin (b := b) co
    have positive := (mid t (by omega) (by omega)).2
    have size := carry.large
    unfold deficit at debt positive
    have big := Nat.pow_le_pow_right (by omega : 0 < b) (by omega : 1 ≤ k-1)
    rw [Nat.pow_one] at big
    exact ⟨⟨k,order,by omega,by omega,by omega⟩,by intro; omega⟩

/-- Only the inputs strictly before the observation are needed. After
it the path is extended by a value above the target. -/
theorem lag (hb : 11 ≤ b) (hB : margin b ≤ B)
    (start : i ≤ t) (finish : t ≤ b^(n-1)) (pos : 0 ≤ x i) (safe : Safe b B x i)
    (small : ∀ j, i ≤ j → j ≤ t → x j < ↑(b^n : Nat))
    (steps : ∀ j, i ≤ j → j < t → 0 ≤ x j →
      x j + digits b (x j).toNat + B - digits b j ≤ x (j+1)) :
    Lag b n t (x t) ∧ (b^(n-1)+3 < t+b → Safe b B x t) := by
  let y := fun j => if j ≤ t then x j else (↑(b^n : Nat) + ↑((b-1)*n) + B : Int)
  have eq (j : Nat) (h : j ≤ t) : y j = x j := if_pos h
  have ready : Safe b B y i := by rw [Safe,eq i start]; exact safe
  have limit (j : Nat) (hj : i ≤ j) (h : j ≤ t) : y j < ↑(b^n : Nat) := by
    rw [eq j h]
    exact small j hj h
  have run : Lower b B (b^n) (b^(n-1)) y i := by
    intro j hj _ nonneg below
    have move : j ≤ t := by
      apply Nat.le_of_not_gt
      intro high
      rw [show y j = _ from if_neg (by omega : ¬ j ≤ t)] at below
      omega
    rw [eq j move] at nonneg below ⊢
    by_cases before : j < t
    · rw [eq _ before]
      exact steps j hj before nonneg
    have := digits_power_bound (by omega : 2 ≤ b) (by omega : (x j).toNat < b^n)
    rw [show y (j+1) = _ from if_neg (by omega : ¬ j+1 ≤ t)]
    omega
  unfold Safe
  rw [← eq t (Nat.le_refl _)]
  exact lag_full hb hB start finish (by rw [eq i start]; exact pos) ready limit run

/-- A launch at clock s of the barrier with time shifted by U. -/
structure Launch (b U s : Nat) (x : Nat → Int) : Prop where
  time : U ≤ s
  nonneg : 0 ≤ x s
  line : ↑(b*s : Nat) ≤ x s + ↑(b*U : Nat) + 2*(b : Int)

theorem Run.shift (R : Run b n i (b^(n-1)) A x) (hb : 11 ≤ b)
    (hA : ↑(margin b)+1 ≤ A) (Ueq : U = b^r) (launch : Launch b U s x)
    (entered : i ≤ s) (start : s ≤ t) (early : t < b^(n-1)) :
    Lag b n (t-U) (x t) := by
  let y := fun j => x (U+j)
  have st := launch.time
  have eq : y (s-U) = x s := by rw [show y (s-U) = x (U+(s-U)) from rfl,Nat.add_sub_of_le st]
  have hs : Safe b (margin b) y (s-U) := by
    have h := launch.line
    have le := Nat.mul_le_mul_left b st
    rw [Safe,eq,Nat.mul_sub]
    omega
  have cap (j : Nat) (h : s-U ≤ j) (u : j ≤ t-U) : y j < ↑(b^n : Nat) :=
    R.below _ (by omega) (by omega)
  have step (j : Nat) (h : s-U ≤ j) (u : j < t-U) (ok : 0 ≤ y j) :
      y j + digits b (y j).toNat + margin b - digits b j ≤ y (j+1) := by
    have dh := Reverse.digits_add_power (by omega : 2 ≤ b) r j
    rw [← Ueq] at dh
    have move := R.step (U+j) (by omega) (by omega)
    change 0 ≤ x (U+j) at ok
    rw [Chart.raw,if_pos ok,Chart.positive] at move
    dsimp only at move
    unfold y
    rw [← Nat.add_assoc]
    omega
  have out := lag hb (Nat.le_refl _) (by omega : s-U ≤ t-U) (by omega : t-U ≤ b^(n-1))
    (by rw [eq]; exact launch.nonneg) hs cap step
  unfold y at out
  rw [Nat.add_sub_of_le (by omega : U ≤ t)] at out
  exact out.1

end Classification.General.PreInner

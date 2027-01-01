import Classification.General.PreWatch

/-!
Observation after n of the b shorter cells. The same calculation works
for the origin of the hold cell and the last subcell before its end.
A positive portion entering later is treated as a fresh entry.
-/
namespace Classification.General.Physical.Pre
open Matched

variable {b i g k J n s T lo hi τ w Y : Nat} {A p : Int}
    {x : Nat → Nat} {allow : Int → Prop}

def allowance (b J k : Nat) := (10*(J+2)+3*b)*b^(k+1)

theorem allowance_of_excess (small : 10*(Y-J*b^(k+1)) ≤ (20+3*b)*b^(k+1)) :
    10*Y ≤ allowance b J k := by
  unfold allowance
  rw [show 10*(J+2)+3*b = 10*J+(20+3*b) by omega,Nat.add_mul,Nat.mul_assoc]
  omega

theorem sample (hb : 128 ≤ b)
    (rot : Rotates (b^(k+1)) allow)
    (short : ShortStart b g allow k) (ends : Ends b g allow k)
    (room : 20*(b*(k+2)) ≤ b^(k+1)) (cost : A.toNat ≤ k+2)
    (reach : PortionHit b A (b^(k+2)) lo hi x τ w)
    (ok : allow p) (phase : PortionPhase b A lo hi x p)
    (init : lo=0 ∨ x lo ≤ b*(k+2))
    (hs : 1 ≤ s) (fit : s < b) (hj : 5 ≤ J) (top : J < b)
    (price : A+J-s = g) (clock : n=b ∨ n=b-1) (time : T=s*b^(k+1)+n*b^k)
    (interior : T < hi) :
    10*x (max lo T) ≤ allowance b J k := by
  have base : 2 ≤ b := by omega
  have start : s*b^(k+1) ≤ T := by omega
  have pos : 0 < s*b^(k+1) := Nat.mul_pos hs (Nat.pow_pos (by omega))
  apply allowance_of_excess
  by_cases lt : T < lo
  · rw [Nat.max_eq_left (Nat.le_of_lt lt)]
    have small := init.resolve_left (by omega)
    have := Nat.le_mul_of_pos_left (b^(k+1)) (by omega : 0 < 20+3*b)
    omega
  rw [Nat.max_eq_right (Nat.le_of_not_lt lt)]
  by_cases above : J*b^(k+1) ≤ x T
  · have step : (b-1)*(k+2) + A.toNat ≤ b*(k+2) := by
      rw [Nat.sub_mul,Nat.one_mul]
      have := Nat.le_mul_of_pos_left (k+2) (by omega : 0 < b)
      omega
    obtain ⟨v,past,inside,atMost,entry,excesses⟩ :=
      excess reach base (by omega) start interior pos step init above
    have stop := reach.clock
    have small : ∀ l, v ≤ l → l ≤ T → x l < b^(k+2) :=
      fun l l₀ l₁ => reach.below _ (by omega) (by omega)
    obtain ⟨run,ph⟩ := pivot (h:=k+2) base (by omega) fit top past atMost (by omega)
      (reach.portion.restrict inside (Nat.le_of_lt interior))
      (phase.restrict inside (Nat.le_of_lt interior)) excesses (fun l l₀ l₁ =>
        small l l₀ (Nat.le_of_lt l₁))
    have last : T-s*b^(k+1) = n*b^k := by omega
    have tag := rot (s*b^(k+1)) (Nat.dvd_mul_left _ _) p ok
    have initial : v-s*b^(k+1)=0 ∨
        20*drop (s*b^(k+1)) (J*b^(k+1)) x (v-s*b^(k+1)) ≤ b^(k+1) := by
      rw [drop_eval _ _ past]
      omega
    have bound := translate_below past atMost excesses small
    simp only [show k+2-1=k+1 by omega,price,last] at run ph
    rw [last] at bound
    have value := watch hb short ends clock hj top (by omega) initial run tag ph bound
    rwa [← last,drop_eval _ _ start] at value
  rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_not_ge above)),Nat.mul_zero]
  exact Nat.zero_le _

end Classification.General.Physical.Pre

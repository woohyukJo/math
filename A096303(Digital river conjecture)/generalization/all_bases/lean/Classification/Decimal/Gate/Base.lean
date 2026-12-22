import Classification.Decimal.Bands

namespace Classification.Decimal.Restart
open Ascend Envelope

def target (i : Nat) := 100*((i+99)/100)

/-- The first integer above or equal to the lower bound x with phase q. -/
def round (q i x : Nat) := x+(i+8*(x+2+q))%9

def least (z : Nat) : Nat → Nat
  | 0 => z+dig z
  | n+1 =>
    let v := z+9*(n+1)
    min (least z n) (v+dig v)

/-- Check a lower bound until it reaches the next multiple of 100
    at or beyond the clock. The starting height is unrestricted. -/
def check : Nat → Nat → Nat → Nat → Bool
  | 0,i,_,x => decide (target i≤x)
  | n+1,i,q,x =>
    let z := round q i x
    let gain := least z 5+3
    decide (target i≤x) ||
      (decide (dig i≤gain) && check n (i+1) (2*q%9) (gain-dig i))

def table :=
  [100,101].all fun i => [1,2,4,5,7,8].all fun q => check (339-i) i q 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : table=true := by decide +kernel

variable {i x y n z : Nat}

/-- Further candidates with the same phase exceed z+45, which already
    dominates z plus the sum of its five decimal digits. -/
theorem leastBound (small : z≤400) (le : z≤y) (same : z%9=y%9) :
    least z 5≤y+D.s y := by
  have f (n : Nat) (u : Nat) (h : u≤n) : least z n≤z+9*u+dig (z+9*u) := by
    induction n with
    | zero => rw [show u=0 by omega,least,Nat.mul_zero,Nat.add_zero];omega
    | succ n ih =>
      rw [least]
      by_cases e : u=n+1
      · subst u;exact Nat.min_le_right _ _
      exact Nat.le_trans (Nat.min_le_left _ _) (ih (by omega))
  by_cases near : y≤z+45
  · have g := f 5 ((y-z)/9) (by omega)
    rw [show z+9*((y-z)/9)=y by omega,← digEq y (by omega)] at g
    exact g
  have g := f 5 0 (by decide)
  rw [Nat.mul_zero,Nat.add_zero,← digEq z (by omega)] at g
  have : D.s z≤45 := D.lowDigits 5 z (by change z<100000;omega)
  omega

theorem ready (hi : i≤339) (top : target i≤x) (ph : Tagged 3 0 i x) :
    ∃ j y, j≤10000 ∧ 10000≤y ∧ Path 3 i x j y := by
  have g : Ready (target i) i x :=
    ⟨Nat.dvd_mul_right _ _,top,.inl (by unfold target;omega)⟩
  apply fromReady (by decide) (by decide) (by omega) g
  unfold Tagged phase at ph
  rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)] at ph
  exact decide_eq_true ph

theorem sound (time : i+n≤339)
    (le : z≤x) (ph : Tagged 3 0 i x)
    (g : check n i (phase 3 0 i x) z=true) :
    ∃ j y, j≤10000 ∧ 10000≤y ∧ Path 3 i x j y := by
  induction n generalizing i x z with
  | zero =>
    rw [check,decide_eq_true_eq] at g
    exact ready (by omega) (by omega) ph
  | succ n ih =>
    by_cases hit : target i≤x
    · exact ready (by omega) hit ph
    simp only [check,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨safe,more⟩ := g.resolve_left (by omega)
    let v := round (phase 3 0 i x) i z
    have rounded : v≤x ∧ v%9=x%9 := by unfold v round phase;omega
    have small : v≤400 := by unfold target at hit;omega
    have bound := leastBound small rounded.1 rounded.2
    have digitValue := digEq i (by omega)
    let y := x+D.s x+3-D.s i
    have step : y+D.s i=x+D.s x+3 := by unfold y;unfold v at bound;omega
    have eq : phase 3 0 (i+1) y=2*phase 3 0 i x%9 := by
      have := residue x
      have := residue i
      unfold phase;omega
    have py : Tagged 3 0 (i+1) y :=
      (Track.step (Track.start (c:=3) (d:=0) (i:=i) (x:=x)) (Nat.le_of_eq step) eq).tagged ph
    rw [← eq] at more
    obtain ⟨j,w,lim,top,p⟩ := ih (by omega) (by unfold v at bound;omega) py more
    exact ⟨j,w,lim,top,.step step p⟩

theorem base (time : i=100 ∨ i=101) (ph : Tagged 3 0 i x) :
    ∃ j y, j≤10000 ∧ 10000≤y ∧ Path 3 i x j y := by
  have g := checked
  simp only [table,List.all_eq_true] at g
  apply sound (n:=339-i) (by omega) (Nat.zero_le x) ph
  exact g i (by simp only [List.mem_cons,List.not_mem_nil,or_false];exact time)
    _ (phases ph)

end Classification.Decimal.Restart

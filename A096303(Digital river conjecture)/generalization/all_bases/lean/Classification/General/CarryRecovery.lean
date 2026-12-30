import Classification.General.HighCarry

/-!
A loss at a high carry is read backwards in the deficit until the
carry clock. At most three more steps restore the barrier. The deficit
is signed, so this proof covers a large overshoot on a recovery step.
-/
namespace Classification.General.Barrier

open Reverse

variable {b B k s T : Nat} {v : Nat → Int}

structure Repair (b B k s T : Nat) (v : Nat → Int) : Prop where
  base : 11 ≤ b
  order : 6 ≤ k
  price : margin b ≤ B
  start : s ≤ T
  first : v s ≤ ↑((b-1)*k)
  before : ∀ t, s ≤ t → t < T → 0 ≤ v t → v t < ↑(b^k : Nat) →
    v (t+1) ≤ v t + digits b (v t).toNat - ↑(b-1 : Nat) - B - digits b (T-1-t)
  after : ∀ j, j ≤ 2 → 0 ≤ v (T+j) → v (T+j) < ↑(b^k : Nat) →
    v (T+j+1) ≤ v (T+j) + digits b (v (T+j)).toNat - ↑((b-1)*k) + 1 - B + digits b j

theorem Repair.control (R : Repair b B k s T v) {t : Nat} (left : s ≤ t) (right : t ≤ T)
    (h : ∀ u, s ≤ u → u < t → 0 ≤ v u) : v t ≤ ↑(carryCap b k) := by
  let x := fun u => (v (T-u)).toNat
  have initial : x (T-s) ≤ (b-1)*k := by
    unfold x
    rw [show T-(T-s)=s by omega]
    have := R.first
    omega
  induction t using Nat.strongRecOn with
  | ind t ih =>
    have seg : Segment b (-(↑(b-1 : Nat) : Int)-↑B) ((b-1)*k) (T-t) (T-s) x := by
      intro u hu hu'
      let w := T-(u+1)
      have low : s ≤ w := by unfold w; omega
      have lt : w < t := by unfold w; omega
      have nonneg := h w low lt
      have prior := ih w lt low (by omega) (fun i a e => h i a (by omega))
      have small := carry_size R.base R.order
      have step := R.before w low (by omega) nonneg (by omega)
      rw [show w+1=T-u by unfold w; omega,show T-1-w=u by unfold w; omega] at step
      by_cases neg : v (T-u) ≤ 0
      · exact .inl (by unfold x; omega)
      exact .inr ⟨x (u+1),Nat.le_refl _,by
        change (↑(v (T-u)).toNat : Int) + digits b u ≤
          ↑(v w).toNat + ↑(digits b (v w).toNat) + _
        omega⟩
    have top := carry_bound R.base R.order R.price (by omega) seg initial
    unfold x at top
    rw [show T-(T-t)=t by omega] at top
    omega

theorem Repair.three (R : Repair b B k s T v) {j : Nat} (hj : j ≤ 3)
    (h : ∀ u, s ≤ u → u < T+j → 0 ≤ v u) :
    3*v (T+j) + (j : Int)*(↑(carryCap b k)+1) ≤ 3*↑(carryCap b k) := by
  induction j with
  | zero =>
    have := R.control R.start (Nat.le_refl _) (by simpa using h)
    simp only [Nat.add_zero,Int.ofNat_zero,Int.zero_mul,Int.add_zero]
    omega
  | succ j ih =>
    have old := ih (by omega) (fun u hu lt => h u hu (by omega))
    have st := R.start
    have nv := h (T+j) (by omega) (by omega)
    have nn : 0 ≤ (j : Int)*(↑(carryCap b k)+1) := Int.mul_nonneg (by omega) (by omega)
    have top : (v (T+j)).toNat ≤ carryCap b k := by omega
    have gain := recovery_charge R.base R.order R.price top
    have := carry_size R.base R.order
    have step := R.after j (by omega) nv (by omega)
    have hb := R.base
    rw [digits_small (by omega : 2 ≤ b) j (by omega)] at step
    rw [Int.natCast_succ,Int.add_mul,Int.one_mul,← Nat.add_assoc]
    omega

/-- A signed deficit returns below zero by T+3. Every preceding
position up to this return stayed in the range of the complement. -/
theorem Repair.recover (R : Repair b B k s T v) :
    ∃ j, s ≤ j ∧ j ≤ T+3 ∧ v j < 0 ∧ ∀ t, s ≤ t → t < j →
      0 ≤ v t ∧ v t < ↑(b^k : Nat) := by
  have st := R.start
  have existsNeg : ∃ j, s ≤ j ∧ j ≤ T+3 ∧ v j < 0 := by
    apply Classical.byContradiction
    intro h
    have stay (u) (hu : s ≤ u) (late : u ≤ T+3) : 0 ≤ v u :=
      Int.le_of_not_gt (fun neg => h ⟨u,hu,late,neg⟩)
    have := R.three (by decide : 3 ≤ 3) (fun u lo lt => stay u lo (by omega))
    have end' := stay (T+3) (by omega) (Nat.le_refl _)
    omega
  obtain ⟨j,left,right,neg⟩ := existsNeg
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases earlier : ∃ i, s ≤ i ∧ i < j ∧ v i < 0
    · obtain ⟨i,lo,lt,h⟩ := earlier
      exact ih i lt lo (by omega) h
    refine ⟨j,left,right,neg,?_⟩
    intro t lo lt
    have ok (r) (hr : s ≤ r) (before : r < j) : 0 ≤ v r :=
      Int.le_of_not_gt fun bad => earlier ⟨r,hr,before,bad⟩
    have := carry_size R.base R.order
    refine ⟨ok t lo lt,?_⟩
    by_cases before : t ≤ T
    · have := R.control lo before (fun u a e => ok u a (by omega))
      omega
    obtain ⟨d,rfl⟩ := Nat.le.dest (show T ≤ t by omega)
    have := R.three (by omega : d ≤ 3) (fun u a e => ok u a (by omega))
    have nn : 0 ≤ (d : Int)*(↑(carryCap b k)+1) := Int.mul_nonneg (by omega) (by omega)
    omega

end Classification.General.Barrier

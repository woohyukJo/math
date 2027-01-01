import Classification.General.PreNarrowShift

/-!
Narrow terminal estimate in FullBand §3, valid more generally when
b ≥ 11 and 1 ≤ a-d < b. The threshold is uniform over all lower
coefficients, all starting clocks, and all allowed phases.
-/
namespace Classification.General.PreNarrow
open Matched LinePortion DigitBand

variable {b m L : Nat} {a d : Int} {allow : Int → Prop}

private theorem finite (m : Nat) (P : Nat → Nat → Prop)
    (each : ∀ i < m, ∃ n, ∀ k ≥ n, P i k) :
    ∃ N, ∀ k ≥ N, ∀ i < m, P i k := by
  induction m with
  | zero => exact ⟨0,by intros; omega⟩
  | succ m ih =>
    obtain ⟨N,prev⟩ := ih (fun i hi => each i (by omega))
    obtain ⟨T,last⟩ := each m (Nat.lt_succ_self _)
    refine ⟨N+T,?_⟩
    intro k hk i lt
    by_cases eq : i=m
    · subst i
      exact last k (by omega)
    exact prev k (by omega) i (by omega)

theorem uniform (hb : 11 ≤ b) (hm : 1 ≤ m) (small : m < b)
    (width : a-d = ↑m) (cap : a ≤ ↑((b+2)/3 : Nat))
    (rot : ∀ k, 8 ≤ k → Rotates (b^k) allow) (peak : LinearPeak b d L allow)
    (unit : ∀ c, Realizes b c 0 allow → a ≤ c)
    (speed : ∀ c, Realizes b c 1 allow → a+m ≤ c) (K : Nat) :
    ∃ N, ∀ k ≥ N, ∀ {A p : Int} {lo hi : Nat} {x : Nat → Nat},
      A ≤ a-1 → lo ≤ hi → hi ≤ (b-1)*b^k → x lo ≤ K*(k+1) →
      ExactPortion b A lo hi x → allow p → PortionPhase b A lo hi x p → x hi < m*b^k := by
  have base : 2 ≤ b := by omega
  obtain ⟨B,initFit⟩ := affine_pow base K K
  obtain ⟨T,subFit⟩ := affine_pow base (L*K) (L*(K+1))
  let P (i k : Nat) := Excludes b (d+↑i-↑(b-m:Nat)) allow 0 (b-1) (b-m) K k
  obtain ⟨H,all⟩ := finite m P
    (fun i hi => exclusion hb hm small width cap rot peak unit speed
      (by omega : d+↑i ≤ a-1) K)
  refine ⟨H+B+T,?_⟩
  intro k hk A p lo hi x low order stop init seg ok phase
  by_cases belowFloor : A < d
  · have h := peak (by omega : A ≤ d-1) order seg ok phase
    have limit : L*(K*(k+1)+1) < b^k := by
      have head := subFit k (by omega)
      rw [Nat.mul_succ K k,Nat.add_assoc,Nat.mul_add,← Nat.mul_assoc]
      exact head
    exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_trans h
      (Nat.mul_le_mul_left _ (Nat.succ_le_succ init))) limit) (Nat.le_mul_of_pos_left _ hm)
  have eq : d+↑(A-d).toNat=A := by omega
  have test : Excludes b (A-↑(b-m:Nat)) allow 0 (b-1) (b-m) K k := by
    rw [← eq]
    exact all k (by omega) (A-d).toNat (by omega)
  exact below hb hm small test order stop init
    (by rw [Nat.mul_succ]; exact initFit _ (by omega)) seg ok phase

theorem bound (hb : 128 ≤ b) (hm : 1 ≤ m) (top : m ≤ 14)
    (width : a-d = ↑m) (cap : a ≤ ↑((b+2)/3 : Nat))
    (rot : ∀ k, 8 ≤ k → Rotates (b^k) allow) (peak : LinearPeak b d L allow)
    (unit : ∀ c, Realizes b c 0 allow → a ≤ c)
    (speed : ∀ c, Realizes b c 1 allow → a+m ≤ c) (K : Nat) :
    ∃ N, ∀ k ≥ N, ∀ {A p : Int} {lo hi : Nat} {x : Nat → Nat},
      A ≤ a-1 → lo ≤ hi → hi ≤ (b-1)*b^k → x lo ≤ K*(k+1) →
      ExactPortion b A lo hi x → allow p → PortionPhase b A lo hi x p → x hi < m*b^k :=
  uniform (by omega) hm (by omega) width cap rot peak unit speed K

end Classification.General.PreNarrow

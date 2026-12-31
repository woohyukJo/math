import Classification.General.UnitWitness

/-!
One induction step for the loss test. The step checks only the two
outside clock intervals. On the middle interval the previous test
applies with the phase advanced by exactly one full clock cell.
-/
namespace Classification.General.UnitTurn

open Matched Projection

variable {b n F G lo hi : Nat} {d p q : Int} {x : Nat → Nat} {allow : Int → Prop}

def Reject (b : Nat) (d p : Int) (n F : Nat) : Prop :=
  ∀ {lo hi : Nat} {x : Nat → Nat}, lo ≤ hi → hi ≤ b^n → x lo ≤ F →
    ExactPortion b d lo hi x → PortionPhase b d lo hi x p →
    (∀ t, lo ≤ t → t < hi → x t < b^n) →
    x hi < b^n ∧ (hi = b^n → 2*x hi ≤ b^n)

theorem Reject.loss (bad : Reject b d p n F) (size : (b-1)*n ≤ F) : Loss b d p n :=
  fun order stop init => bad order stop (Nat.le_trans init size)

def First (b : Nat) (d : Int) (allow : Int → Prop) (n F G : Nat) : Prop :=
  ∀ {p : Int} {lo hi : Nat} {x : Nat → Nat}, lo ≤ hi → hi ≤ b^n → x lo ≤ G →
    BeforeTop b d (b^(n+1)) lo hi x → allow p → PortionPhase b d lo hi x p →
      x hi < 2*b^n ∧ (hi = b^n → x hi ≤ b^n+F)

def Final (b : Nat) (d : Int) (allow : Int → Prop) (n : Nat) : Prop :=
  ∀ {p : Int} {lo hi : Nat} {x : Nat → Nat}, lo ≤ hi → hi ≤ b^(n+1) → 2*b^n ≤ hi →
    2*x (max lo (2*b^n)) ≤ 3*b^n → BeforeTop b d (b^(n+1)) lo hi x →
    allow p → PortionPhase b d lo hi x p → 2*x hi ≤ b^(n+1)

structure Transfer (b : Nat) (d : Int) (allow : Int → Prop) (n F G : Nat) : Prop where
  base : 5 ≤ b
  cost : d ≤ 1
  bound : (b-1)*n ≤ F
  small : F < b^n
  next : G < b^n
  first : First b d allow n F G
  last : Final b d allow n

variable (st : Transfer b d allow n F G)
include st

theorem Transfer.central (loss : Reject b d q n F)
    (tag : ((2:Int)^(b^n)*p)%↑(b-1) = q%↑(b-1))
    (start : b^n ≤ lo) (order : lo ≤ hi) (stop : hi ≤ 2*b^n)
    (init : x lo ≤ b^n+F) (seg : ExactPortion b d lo hi x)
    (phase : PortionPhase b d lo hi x p) :
    x hi < 2*b^n ∧ (hi = 2*b^n → 2*x hi ≤ 3*b^n) := by
  have hb : 2 ≤ b := by have := st.base; omega
  have test (s : Nat) (l : lo ≤ s) (u : s ≤ hi)
      (under : ∀ i, lo ≤ i → i < s → x i < 2*b^n) (hit : b^n ≤ x s) :
      x s < 2*b^n ∧ (s = 2*b^n → 2*x s ≤ 3*b^n) := by
    have fresh (t : Nat) (lt : lo ≤ t) (ut : t < s) (low : x t < b^n) :
        x (t+1) ≤ b^n+F := by
      have := st.cost
      have := st.bound
      have := digits_power_bound hb low
      have step := seg t lt (by omega)
      unfold Chart.positive at step
      omega
    obtain ⟨i,li,ui,entry,above⟩ := last_entry l init fresh hit
    have path := (seg.restrict li u).matched hb (h:=n) (d:=1)
      (by rw [Nat.one_mul] : b^n=1*b^n) (by omega) (by omega) above
      (fun j lj uj => by have := under j (by omega) uj; omega)
    have norm := (phase.restrict li u).matched (by omega : b^n ≤ i) (by omega) above
    have bound := loss (by omega : i-b^n ≤ s-b^n) (by omega)
      (by rw [cut,Nat.add_sub_of_le (by omega : b^n ≤ i)]; omega : cut (b^n) x (i-b^n) ≤ F)
      path (fun j lj uj => (norm j lj uj).congr tag) (by
        intro j lj uj
        have := under (b^n+j) (by omega) (by omega)
        rw [cut]
        omega)
    rw [cut,Nat.add_sub_of_le (by omega : b^n ≤ s)] at bound
    exact ⟨by omega,fun h => by have := bound.2 (by omega); omega⟩
  by_cases earlier : ∃ t, lo ≤ t ∧ t < hi ∧ 2*b^n ≤ x t
  · obtain ⟨t,lt,ut,h⟩ := earlier
    have := st.small
    obtain ⟨s,ls,us,hit,first⟩ := WidePrice.crossing lt (by omega : x lo < 2*b^n) h
    exact (Nat.not_lt.mpr hit (test s (by omega) (by omega) first (by omega)).1).elim
  by_cases hit : b^n ≤ x hi
  · exact test hi order (Nat.le_refl _)
      (fun t l u => Nat.lt_of_not_ge fun h => earlier ⟨t,l,u,h⟩) hit
  exact ⟨by omega,by omega⟩

theorem Transfer.advance (loss : Reject b d q n F) (ok : allow p)
    (tag : ((2:Int)^(b^n)*p)%↑(b-1) = q%↑(b-1)) :
    Reject b d p (n+1) G := by
  intro lo hi x order stop init seg phase below
  have top : BeforeTop b d (b^(n+1)) lo hi x := ⟨seg,below⟩
  have full : 2*b^n < b^(n+1) := WidePrice.double_lt (by have := st.base; omega) _
  have first (t) (lt : lo ≤ t) (ut : t ≤ hi) (short : t ≤ b^n) :
      x t < 2*b^n ∧ (t = b^n → x t ≤ b^n+F) :=
    st.first lt short init ⟨seg.restrict (Nat.le_refl _) ut,
      fun j lj uj => below j lj (by omega)⟩ ok (phase.restrict (Nat.le_refl _) ut)
  have central (t) (lt : lo ≤ t) (long : b^n ≤ t) (ut : t ≤ hi) (mid : t ≤ 2*b^n) :
      x t < 2*b^n ∧ (t = 2*b^n → 2*x t ≤ 3*b^n) := by
    have small : x (max lo (b^n)) ≤ b^n+F := by
      by_cases le : lo ≤ b^n
      · rw [Nat.max_eq_right le]
        exact (first _ le (by omega) (Nat.le_refl _)).2 rfl
      rw [Nat.max_eq_left (by omega : b^n ≤ lo)]
      have := st.next
      omega
    exact st.central loss tag (Nat.le_max_right _ _) (by omega) mid small
      (seg.restrict (Nat.le_max_left _ _) ut) (phase.restrict (Nat.le_max_left _ _) ut)
  by_cases short : hi ≤ b^n
  · have := first _ order (Nat.le_refl _) short
    exact ⟨by omega,by omega⟩
  by_cases mid : hi ≤ 2*b^n
  · have := central _ order (by omega) (Nat.le_refl _) mid
    exact ⟨by omega,by omega⟩
  have start : 2*x (max lo (2*b^n)) ≤ 3*b^n := by
    by_cases le : lo ≤ 2*b^n
    · rw [Nat.max_eq_right le]
      exact (central _ le (by omega) (by omega) (Nat.le_refl _)).2 rfl
    rw [Nat.max_eq_left (by omega : 2*b^n ≤ lo)]
    have := st.next
    omega
  have := st.last order stop (by omega) start top ok phase
  exact ⟨by omega,fun _ => this⟩

end Classification.General.UnitTurn

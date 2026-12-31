import Classification.General.UnitTail
import Classification.General.WideMove

/-! A line witness crosses a chosen cell from a controlled entry.
Both kinds of record count, an earlier first hit and a large endpoint. -/
namespace Classification.General.UnitTurn

open Matched Projection

variable {b n m lo hi Y E : Nat} {d p q : Int} {x : Nat → Nat}

/-- One phase at order n. A path may cease to exist before the deadline.
Test it at a first hit or at the deadline, whichever comes first. -/
def Loss (b : Nat) (d p : Int) (n : Nat) : Prop :=
  ∀ {lo hi : Nat} {x : Nat → Nat}, lo ≤ hi → hi ≤ b^n → x lo ≤ (b-1)*n →
    ExactPortion b d lo hi x → PortionPhase b d lo hi x p →
    (∀ t, lo ≤ t → t < hi → x t < b^n) →
    x hi < b^n ∧ (hi = b^n → 2*x hi ≤ b^n)

theorem last_entry (le : lo ≤ hi) (init : x lo ≤ Y+E)
    (fresh : ∀ t, lo ≤ t → t < hi → x t < Y → x (t+1) ≤ Y+E) (hit : Y ≤ x hi) :
    ∃ i, lo ≤ i ∧ i ≤ hi ∧ x i ≤ Y+E ∧ ∀ t, i ≤ t → t ≤ hi → Y ≤ x t := by
  induction hi with
  | zero =>
    exact ⟨0,le,Nat.le_refl _,by rwa [show 0 = lo by omega],fun t _ u =>
      by rwa [show t = 0 by omega]⟩
  | succ j ih =>
    by_cases now : lo = j+1 ∨ x j < Y
    · refine ⟨j+1,le,Nat.le_refl _,?_,fun t l u => by rwa [show t=j+1 by omega]⟩
      rcases now with h|h
      · rwa [← h]
      by_cases first : lo = j+1
      · rwa [← first]
      exact fresh _ (by omega) (Nat.lt_succ_self _) h
    obtain ⟨i,l,u,small,above⟩ := ih (by omega) (fun t lt ut => fresh t lt (by omega)) (by omega)
    refine ⟨i,l,by omega,small,?_⟩
    intro t lt ut
    by_cases eq : t = j+1
    · rwa [eq]
    exact above t lt (by omega)

theorem inherited (hb : 2 ≤ b) (hm : 1 ≤ m) (mb : m < b)
    (value : Y = m*b^n) (cost : d ≤ 1)
    (seg : ExactPortion b d Y (Y+b^n) x)
    (close : ∀ t, Y ≤ t → t < Y+b^n → Y ≤ x t+b^n)
    (t : Nat) (l : Y ≤ t) (u : t < Y+b^n) (under : x t < Y) :
    x (t+1) ≤ Y+(b-1)*n := by
  have line := close _ l u
  have eq : (m-1)*b^n+b^n = Y := by rw [← Nat.succ_mul,show (m-1).succ=m by omega,value]
  have pos := digits_prefix hb (m-1) n (x t-(m-1)*b^n) (by omega)
  rw [Nat.add_sub_of_le (by omega),digits_small hb (m-1) (by omega)] at pos
  have := digits_power_bound hb (by omega : x t-(m-1)*b^n < b^n)
  have clock := digits_prefix hb m n (t-Y) (by omega)
  rw [← value,Nat.add_sub_of_le l,digits_small hb m mb] at clock
  have := seg t l u
  unfold Chart.positive at this
  omega

theorem loss_cell (hb : 2 ≤ b) (hm : 1 ≤ m) (mb : m < b)
    (value : Y = m*b^n) (cost : d ≤ 1) (small : (b-1)*n < b^n)
    (seg : ExactPortion b d Y (Y+b^n) x)
    (phase : PortionPhase b d Y (Y+b^n) x p)
    (tag : ((2:Int)^Y*p) % ↑(b-1) = q % ↑(b-1))
    (init : x Y ≤ Y+(b-1)*n)
    (close : ∀ t, Y ≤ t → t < Y+b^n → Y ≤ x t+b^n)
    (loss : Loss b d q n) : 2*x (Y+b^n) ≤ 2*Y+b^n := by
  have localBound (t : Nat) (l : Y ≤ t) (u : t ≤ Y+b^n)
      (first : ∀ j, Y ≤ j → j < t → x j < Y+b^n) (hit : Y ≤ x t) :
      x t < Y+b^n ∧ (t = Y+b^n → 2*x t ≤ 2*Y+b^n) := by
    obtain ⟨i,li,ui,entry,above⟩ := last_entry l init
      (fun j lj uj => inherited hb hm mb value cost seg close j lj (by omega)) hit
    have path := (seg.restrict li u).matched hb value li u above
      (fun j lj uj => first j (by omega) uj)
    have norm := (phase.restrict li u).matched li l above
    have bound := loss (by omega : i-Y ≤ t-Y) (by omega)
      (by rw [cut,Nat.add_sub_of_le li]; omega : cut Y x (i-Y) ≤ (b-1)*n)
      path (fun j lj uj => (norm j lj uj).congr tag) (by
        intro j lj uj
        have := first (Y+j) (by omega) (by omega)
        rw [cut]
        omega)
    rw [cut,Nat.add_sub_of_le l] at bound
    exact ⟨by omega,fun h => by have := bound.2 (by omega); omega⟩
  by_cases earlier : ∃ j, Y ≤ j ∧ j < Y+b^n ∧ Y+b^n ≤ x j
  · obtain ⟨j,l,u,h⟩ := earlier
    obtain ⟨t,lt,ut,hit,first⟩ := WidePrice.crossing l (by omega : x Y < Y+b^n) h
    exact (Nat.not_lt.mpr hit (localBound t (by omega) (by omega) first (by omega)).1).elim
  by_cases ok : Y ≤ x (Y+b^n)
  · exact (localBound _ (by omega) (Nat.le_refl _)
      (fun j l u => Nat.lt_of_not_ge fun h => earlier ⟨j,l,u,h⟩) ok).2 rfl
  omega

end Classification.General.UnitTurn

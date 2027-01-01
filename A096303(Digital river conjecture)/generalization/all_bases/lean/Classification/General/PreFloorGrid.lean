import Classification.General.PreFloorStage

/-!
The child estimates concatenate through all b children. The parent
may start inside any child, and its terminal output can be a first
hit. Only inputs are required to lie below the parent power.
-/
namespace Classification.General.PreFloor.Stage
open Matched

variable {r : Obstruction.Row} {width : Nat → Nat} {i q h j lo hi : Nat}
  {A p : Int} {x : Nat → Nat}
variable (s : Stage r width i q h A)
include s

theorem cell (hj : j < r.b) (start : j*r.b^(h-1) ≤ lo)
    (order : lo ≤ hi) (stop : hi ≤ (j+1)*r.b^(h-1))
    (path : BeforeTop r.b A (r.b^(h+1)) lo hi x)
    (ok : Group r i p) (tag : PortionPhase r.b A lo hi x p)
    (init : x lo+9*r.b ≤ j*r.b^h+r.b^(h-1)) (budget : x lo ≤ j*r.b^h+width h) :
    x hi < (j+1)*r.b^h+r.b^h ∧
    (hi=(j+1)*r.b^(h-1) → x hi ≤ (j+1)*r.b^h+(r.b-1)*h+A.toNat) := by
  have depth := s.depth
  have pos := Nat.pow_pos (n:=h) (by have := s.hb; omega : 0 < r.b)
  have low := s.space
  have last : hi ≤ r.b^h := by
    have le := Nat.mul_le_mul_right (r.b^(h-1)) hj
    rw [← Nat.pow_succ',show (h-1).succ=h by omega] at le
    exact Nat.le_trans stop le
  by_cases high : j*r.b^h ≤ x hi
  · let T := j*r.b^(h-1)
    let Y := j*r.b^h
    have allowance := s.carry h (by omega)
    have fit := Nat.mul_le_mul_left (r.b-1) (by omega : h≤h+1)
    let E := min (r.b^(h-1)-9*r.b) (width h)
    obtain ⟨v,l,u,snap,above⟩ := s.entry hj order last path.portion start
      (by unfold E; omega : (r.b-1)*h+A.toNat ≤ E) (by unfold E; omega) high
    have left := Nat.le_trans start l
    have right := Nat.le_trans left u
    obtain ⟨seg,phase⟩ := lifted s.hb (by omega) hj
      ⟨path.portion.restrict l (Nat.le_refl _),fun _ a b => path.below _ (Nat.le_trans l a) b⟩
      (tag.restrict l (Nat.le_refl _)) left u last above
    have small : drop T Y x (v-T)+9*r.b ≤ r.b^(h-1) := by
      rw [drop_eval _ _ left]
      unfold Y E at *
      omega
    have finish : hi-T ≤ r.b^(h-1) := by unfold T; rw [Nat.succ_mul] at stop; omega
    have paid : drop T Y x (v-T) ≤ width h := by
      rw [drop_eval _ _ left]
      unfold Y E at *
      omega
    have bound := s.estimate h s.order (Nat.sub_le_sub_right u T) finish small paid seg (s.phase ok j) phase
    rw [drop_eval _ _ right] at bound
    rw [Nat.succ_mul j (r.b^h)]
    refine ⟨by omega,?_⟩
    intro eq
    rw [Nat.succ_mul] at eq
    have := bound.2 (by unfold T; omega)
    omega
  rw [Nat.succ_mul j (r.b^h)]
  omega

theorem grid (hj : j ≤ r.b) (order : lo ≤ hi) (stop : hi ≤ j*r.b^(h-1))
    (path : BeforeTop r.b A (r.b^(h+1)) lo hi x)
    (ok : Group r i p) (tag : PortionPhase r.b A lo hi x p)
    (init : x lo+9*r.b ≤ r.b^(h-1)) (entryBound : x lo ≤ width h) :
    x hi < j*r.b^h+r.b^h ∧
    (1 ≤ j → hi=j*r.b^(h-1) → x hi ≤ j*r.b^h+(r.b-1)*h+A.toNat) := by
  have hb := s.base
  have room := s.space
  have len := Nat.pow_le_pow_right (by omega : 0 < r.b) (Nat.sub_le h 1)
  induction j generalizing hi with
  | zero =>
    rw [Nat.zero_mul] at stop
    rw [Nat.zero_mul,show hi=lo by omega]
    omega
  | succ j ih =>
    have prev (t : Nat) (l : lo ≤ t) (u : t ≤ hi) (endtime : t ≤ j*r.b^(h-1)) :=
      ih (by omega) l endtime
        ⟨path.portion.restrict (Nat.le_refl _) u,fun _ a b => path.below _ a (Nat.lt_of_lt_of_le b u)⟩
        (tag.restrict (Nat.le_refl _) u)
    by_cases old : hi ≤ j*r.b^(h-1)
    · have := (prev hi order (Nat.le_refl _) old).1
      rw [Nat.succ_mul]
      omega
    let t := max lo (j*r.b^(h-1))
    have left : lo ≤ t := Nat.le_max_left _ _
    have start : j*r.b^(h-1) ≤ t := Nat.le_max_right _ _
    have right : t ≤ hi := by unfold t; omega
    have atStart : x t+9*r.b ≤ j*r.b^h+r.b^(h-1) := by
      by_cases new : j*r.b^(h-1) ≤ lo
      · rw [show t=lo from Nat.max_eq_left new]; omega
      have pos : 1 ≤ j := by
        by_cases zero : j=0
        · rw [zero,Nat.zero_mul] at new; omega
        omega
      have eq : t=j*r.b^(h-1) := Nat.max_eq_right (by omega)
      have := (prev t left right (Nat.le_of_eq eq)).2 pos eq
      omega
    have inBudget : x t ≤ j*r.b^h+width h := by
      by_cases new : j*r.b^(h-1) ≤ lo
      · rw [show t=lo from Nat.max_eq_left new];omega
      have pos : 1 ≤ j := by
        by_cases zero : j=0
        · rw [zero,Nat.zero_mul] at new;omega
        omega
      have eq : t=j*r.b^(h-1) := Nat.max_eq_right (by omega)
      have := (prev t left right (Nat.le_of_eq eq)).2 pos eq
      have := s.carry h (by have := s.depth;omega)
      have := Nat.mul_le_mul_left (r.b-1) (by omega : h≤h+1)
      omega
    have bound := s.cell (by omega : j < r.b) start right stop
      ⟨path.portion.restrict left (Nat.le_refl _),fun _ l u => path.below _ (Nat.le_trans left l) u⟩
      ok (tag.restrict left (Nat.le_refl _)) atStart inBudget
    exact ⟨bound.1,fun _ => bound.2⟩

end Classification.General.PreFloor.Stage

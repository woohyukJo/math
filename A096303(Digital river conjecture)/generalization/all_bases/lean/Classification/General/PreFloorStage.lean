import Classification.General.PreFloorCap

/-! Aligned subcells in the parent of order h. The charge on the
clock leading digit cancels the position leading digit. A crossing
from below the pivot costs at most (b-1)h + A⁺ even though the
parent's position has h+1 digits. -/
namespace Classification.General.PreFloor
open Matched

structure Stage (r : Obstruction.Row) (D : Requests.Data) (i q h : Nat) (A : Int) : Prop where
  checked : PeakBatch.parts.all PeakBatch.Part.test = true
  mem : (r,D) ∈ Requests.records
  base : 128 ≤ r.b
  idx : i < r.groups
  depth : 17 ≤ h
  fit : q < r.b
  price : A ≤ ↑r.b
  cheap : A+1-↑q ≤ D.floorMin-1
  early : Early r i q A

variable {b h j t lo hi : Nat} {A p : Int} {x : Nat → Nat}

theorem crossing (hb : 2 ≤ b) (hh : 1 ≤ h) (hj : j < b)
    (start : j*b^(h-1) ≤ t) (stop : t < b^h) (under : x t < j*b^h)
    (step : (x (t+1):Int)=Chart.positive b A t (x t)) :
    x (t+1) ≤ j*b^h+(b-1)*h+A.toNat := by
  have pos : 0 < b^h := Nat.pow_pos (by omega)
  have lt := (Nat.div_lt_iff_lt_mul pos).mpr under
  have rem := Nat.mod_lt (x t) pos
  have bits := digits_prefix hb (x t/b^h) h _ rem
  rw [Nat.mul_comm (x t/b^h),Nat.div_add_mod,digits_small hb (x t/b^h) (by omega)] at bits
  have bounds := digits_power_bound hb rem
  have time := clock_split hb hh hj start stop
  rw [digits_shift hb,digits_small hb _ hj] at time
  unfold Chart.positive at step
  omega

theorem lifted (hb : 2 ≤ b) (hh : 1 ≤ h) (hj : j < b)
    (path : BeforeTop b A (b^(h+1)) lo hi x) (tag : PortionPhase b A lo hi x p)
    (start : j*b^(h-1) ≤ lo) (ord : lo ≤ hi) (stop : hi ≤ b^h)
    (above : ∀ t, lo ≤ t → t ≤ hi → j*b^h ≤ x t) :
    ExactPortion b A (lo-j*b^(h-1)) (hi-j*b^(h-1)) (drop (j*b^(h-1)) (j*b^h) x) ∧
    PortionPhase b A (lo-j*b^(h-1)) (hi-j*b^(h-1)) (drop (j*b^(h-1)) (j*b^h) x)
      ((2:Int)^(j*b^(h-1))*p) := by
  have res := WidePrice.strip hb path.portion tag start (Nat.le_trans start ord) above
    (fun t l u => clock_split hb hh hj (Nat.le_trans start l) (Nat.lt_of_lt_of_le u stop))
    (fun t l u => clock_split (h:=h+1) hb (by omega) hj (above t l (Nat.le_of_lt u))
      (path.below _ l u))
  rwa [coefficient,digits_shift hb,digits_shift hb,Int.add_sub_cancel] at res

variable {r : Obstruction.Row} {D : Requests.Data} {i q : Nat}

namespace Stage
variable (s : Stage r D i q h A)
include s

theorem hb : 2 ≤ r.b := Nat.le_trans (by decide) s.base

theorem space : (r.b-1)*h+A.toNat+9*r.b ≤ r.b^(h-1) := by
  have := s.depth
  have size := (room s.base (by omega : 16 ≤ h-1) s.price).2
  rw [Nat.sub_add_cancel (by omega : 1 ≤ h)] at size
  exact Nat.le_trans (Nat.le_of_lt size)
    (Nat.pow_le_pow_right (by have := s.hb; omega) (by omega))

theorem entry (hj : j < r.b) (order : lo ≤ hi) (stop : hi ≤ r.b^h)
    (path : ExactPortion r.b A lo hi x)
    (start : j*r.b^(h-1) ≤ lo) {E : Nat} (fee : (r.b-1)*h+A.toNat ≤ E)
    (init : x lo ≤ j*r.b^h+E) (high : j*r.b^h ≤ x hi) :
    ∃ v, lo ≤ v ∧ v ≤ hi ∧ x v ≤ j*r.b^h+E ∧ ∀ t, v ≤ t → t ≤ hi → j*r.b^h ≤ x t := by
  apply UnitTurn.last_entry order init _ high
  intro t l u low
  have := crossing s.hb (by have := s.depth; omega : 1 ≤ h) hj (Nat.le_trans start l)
    (Nat.lt_of_lt_of_le u stop) low (path t l u)
  omega

theorem phase (ok : Group r i p) (j : Nat) : Group r i ((2:Int)^(j*r.b^(h-1))*p) :=
  rotates_group (List.of_mem_zip s.mem).1 (by have := s.depth; omega : 8 ≤ h-1)
    i _ (Nat.dvd_mul_left _ _) _ ok

end Stage
end Classification.General.PreFloor

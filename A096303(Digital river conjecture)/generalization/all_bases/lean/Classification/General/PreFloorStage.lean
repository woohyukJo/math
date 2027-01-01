import Classification.General.PreFloorCap

/-! Aligned subcells in the parent of order h. The charge on the
clock leading digit cancels the position leading digit. A crossing
from below the pivot costs at most (b-1)h + A⁺ even though the
parent's position has h+1 digits. -/
namespace Classification.General.PreFloor
open Matched

/-- A cell of order k-1 enjoys a two-cell upper bound and a
one-cell terminal bound. The entry allowance can be much smaller
than the full cell, as in the polynomial estimate for large bases. -/
structure Supply (r : Obstruction.Row) (width : Nat → Nat) (i first : Nat) (A : Int) : Prop where
  base : 128 ≤ r.b
  min : 17 ≤ first
  price : A ≤ ↑r.b
  carry : ∀ h ≥ 16, (r.b-1)*(h+1)+A.toNat ≤ width h
  rotate : ∀ h ≥ first, Rotates (r.b^(h-1)) (Group r i)
  estimate : ∀ k ≥ first, ∀ {l t : Nat} {f : Nat → Nat} {p : Int},
    l ≤ t → t ≤ r.b^(k-1) → f l+9*r.b ≤ r.b^(k-1) → f l ≤ width k →
    ExactPortion r.b A l t f → Group r i p → PortionPhase r.b A l t f p →
    f t < r.b^k+r.b^k ∧ (t=r.b^(k-1) → f t ≤ r.b^k+(r.b-1)*k+A.toNat)

structure Stage (r : Obstruction.Row) (width : Nat → Nat) (i first h : Nat) (A : Int) : Prop extends
    Supply r width i first A where
  order : first ≤ h

def whole (r : Obstruction.Row) (k : Nat) := r.b^(k-1)

theorem from_checked {r : Obstruction.Row} {D : Requests.Data} {i q : Nat} {A : Int}
    (checked : PeakBatch.parts.all PeakBatch.Part.test = true)
    (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b) (idx : i < r.groups)
    (fit : q < r.b) (price : A ≤ ↑r.b) (cheap : A+1-↑q ≤ D.floorMin-1)
    (early : Early r i q A) : Supply r (whole r) i 17 A := by
  refine ⟨hb,Nat.le_refl _,price,?_,?_,?_⟩
  · intro h depth
    have power := (room hb depth price).2
    exact Nat.le_trans (by omega : (r.b-1)*(h+1)+A.toNat ≤ r.b^((h-2)/2))
      (Nat.pow_le_pow_right (by omega) (by omega : (h-2)/2 ≤ h-1))
  · intro k hk
    exact rotates_group (List.of_mem_zip mem).1 (by omega : 8 ≤ k-1) i
  intro h depth lo hi x p le stop small _ path ok tag
  have init : x lo ≤ r.b^(h-1+1)+(r.b-1)*(h-1+1)+A.toNat := by
    have := Nat.pow_le_pow_right (by omega : 0 < r.b) (by omega : h-1 ≤ h-1+1)
    omega
  have e := early (h-1) (by omega) le stop small path ok tag
  have bound := cap checked mem hb idx (by omega : 16 ≤ h-1) fit price cheap
    le stop path ok tag init e
  rw [Nat.sub_add_cancel (by omega : 1≤h)] at bound
  have := Nat.pow_le_pow_right (by omega : 0<r.b) (by omega : (h-1-2)/2≤h)
  exact ⟨by omega,bound.2⟩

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

variable {r : Obstruction.Row} {width : Nat → Nat} {i q : Nat}

namespace Stage
variable (s : Stage r width i q h A)
include s

theorem depth : 17 ≤ h := Nat.le_trans s.min s.order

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
  s.rotate h s.order _ (Nat.dvd_mul_left _ _) _ ok

end Stage
end Classification.General.PreFloor

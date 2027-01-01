import Classification.General.PreMark

/-!
At a zero lead there are two possible prices, g and g+1. If a
preceding phase exceeds g, the bound on the very last deficit forces
that phase into the upper interval in the single-step test.
-/
namespace Classification.General.PreTail

variable {r : Obstruction.Row} {i p a g L : Nat}

theorem Inverse.last (w : Inverse r a p L) (hb : 3 ≤ r.b)
    (pos : 1 ≤ g) (price : g ≤ a) (near : a ≤ g+1) :
    phase r p 0 ≤ g ∨ r.b-1+g ≤ 2*phase r p 0+1 := by
  by_cases le : phase r p 0 ≤ g
  · exact .inl le
  right
  obtain ⟨v,phases,top,_⟩ := w
  have lt : phase r p 0 < r.b-1 := Nat.mod_lt _ (by omega)
  have eq := phases 0 (Nat.zero_le L)
  rw [Nat.add_zero,Nat.mod_eq_of_lt (show a-1 < r.b-1 by omega)] at eq
  have low : r.b-1 ≤ v 0 + phase r p 0 := by
    apply Nat.le_of_not_gt
    intro small
    rw [Nat.mod_eq_of_lt small] at eq
    omega
  rw [Nat.mod_eq_sub_mod low] at eq
  have high : v 0 + phase r p 0 - (r.b-1) < r.b-1 := by
    apply Nat.lt_of_not_ge
    intro big
    rw [Nat.mod_eq_sub_mod big] at eq
    rw [Nat.mod_eq_of_lt (by omega)] at eq
    omega
  rw [Nat.mod_eq_of_lt high] at eq
  rw [digits_small (by omega : 2 ≤ r.b) _ (by omega)] at top
  omega

theorem Supported.last (w : Supported r i a) (hb : 3 ≤ r.b)
    (pos : 1 ≤ g) (price : g ≤ a) (near : a ≤ g+1) :
    ∀ p, prev r i p → phase r p 0 ≤ g ∨ r.b-1+g ≤ 2*phase r p 0+1 :=
  fun p hp => (w p hp).last hb pos price near

theorem low_bound (hb : 3 ≤ r.b) : 2*low r < r.b-1 := by
  have bound (xs : List Nat) (t : Nat) (ht : 2*t < r.b-1) :
      2*xs.foldl (fun m d => if 2*d < r.b-1 then max m d else m) t < r.b-1 := by
    induction xs generalizing t with
    | nil => exact ht
    | cons x xs ih =>
      rw [List.foldl_cons]
      apply ih
      split <;> omega
  exact bound _ _ (by omega)

end Classification.General.PreTail

namespace Classification.General.Physical.Pre
open GroupTiming SiteTiming Matched OrderedCharge.Batch PreTail

variable {r : Obstruction.Row} {D : Requests.Data} {i : Nat}

def margins (D : Requests.Data) := decide (6 ≤ D.speedMin ∧ D.C-D.floorMin ≤ 14)

set_option maxRecDepth 8000 in
theorem all_margins : WideWitness.broad.all (fun u => margins u.2) = true := by decide +kernel

theorem room (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b) :
    6 ≤ D.speedMin ∧ D.C-D.floorMin ≤ 14 := by
  have row : (r,D) ∈ WideWitness.broad := List.mem_filter.mpr ⟨mem,decide_eq_true hb⟩
  exact of_decide_eq_true (List.all_eq_true.mp all_margins _ row)

theorem local_speed (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b)
    (hi : i < r.groups) : (↑(D.speed[i]?.getD 0) : Int) = D.speedMin := by
  have cov := Requests.record_covered mem
  have idx : i < D.speed.length := by rw [cov.shape.2.2.2.1]; exact hi
  rw [List.getElem?_eq_getElem idx]
  cases eq : D.cap with
  | none => have := (cov.direct eq).1; omega
  | some top => exact (cov.broad _ eq).2.2.2.1 _ (List.getElem_mem idx)

def Backward (r : Obstruction.Row) (i a : Nat) : Prop :=
  a ≤ low r+2 ∧ (Supported r i a ∨ Supported r i (a+1))

theorem Backward.candidate (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b)
    (price : Speeds r D) (hi : i < r.groups) (late : Backward r i (fastAt r D i)) :
    Candidate r D i (fastAt r D i) := by
  have le := (fast_spec price hi).1
  have lower := (room mem hb).1
  have := local_speed mem hb hi
  refine ⟨by omega,le,late.1,?_,late.2⟩
  rcases late.2 with h|h
  · exact h.last (by omega) (by omega) (by omega) (by omega)
  exact h.last (by omega) (by omega) (by omega) (by omega)

end Classification.General.Physical.Pre

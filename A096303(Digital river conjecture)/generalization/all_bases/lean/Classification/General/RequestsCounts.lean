import Classification.General.RequestsData

/-!
Count the requested tests before repeated mass tuples are identified.
The length of the list of sites agrees with a direct count of surviving
groups, including every group in blocks zero and one.
-/

namespace Classification.General.Requests

open Obstruction

variable {r : Row}

def blockCount (r : Row) (j : Nat) : Nat :=
  if j < 2 then r.table.second.length
  else (column r.table j).countP (fun a => !a.isEmpty)

private theorem indexed (c : Column) :
    (List.range c.length).map (entries c) = c := by
  apply List.ext_getElem (by simp)
  intro i _ hi
  simp only [List.getElem_map, List.getElem_range, entries, List.getElem?_eq_getElem hi]
  rfl

private theorem block_count (hr : r ∈ rows) (j : Nat) :
    ((List.range r.table.second.length).filter (needed r j)).length = blockCount r j := by
  unfold needed
  by_cases hj : j < 2
  · rw [List.filter_eq_self.mpr (by simp [hj]), List.length_range, blockCount, if_pos hj]
  · have width := length_column (row_first_empty hr).shape (by omega : 2 ≤ j)
    simp only [blockCount, if_neg hj, ← List.countP_eq_length_filter]
    have h := congrArg (List.countP fun a : List Nat => !a.isEmpty) (indexed (column r.table j))
    rw [List.countP_map, width] at h
    simpa [Function.comp_def, needed, hj, live] using h

def countFrom (first : Nat) (r : Row) :=
  ((List.range r.J).map fun j => if first ≤ j then blockCount r j else 0).sum

theorem countFrom_eq (hr : r ∈ rows) (first : Nat) :
    ((sites r).filter fun p => decide (first ≤ p.1)).length = countFrom first r := by
  rw [sites, List.filter_flatMap, List.length_flatMap, countFrom]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  by_cases h : first ≤ j
  · simp [List.filter_map, Function.comp_def, h, block_count hr]
  · simp [List.filter_map, Function.comp_def, h]

theorem listed_countFrom (first : Nat) :
    ((rows.flatMap sites).filter fun p => decide (first ≤ p.1)).length =
      (rows.map (countFrom first)).sum := by
  rw [List.filter_flatMap, List.length_flatMap]
  exact congrArg List.sum (List.map_congr_left fun _ hr => countFrom_eq hr first)

theorem site_count : (rows.flatMap sites).length = 13017 := by
  have h := listed_countFrom 0
  rw [List.filter_eq_self.mpr (by simp)] at h
  rw [h]
  decide +kernel

theorem later_site_count :
    ((rows.flatMap sites).filter fun p => decide (3 ≤ p.1)).length = 1684 := by
  rw [listed_countFrom]
  decide +kernel

theorem guard_count : (estimates.filter (fun d => d.cap.isSome)).length = 742 := by
  decide +kernel

end Classification.General.Requests

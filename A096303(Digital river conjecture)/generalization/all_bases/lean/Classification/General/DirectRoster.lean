import Classification.General.OutputTests
import Classification.General.OrderedRoster
import Classification.General.PeakBatch

/-!
The post-hold branch in bases 11 to 127. A group is requested only
if the dummy label is absent at block two or at some higher block.
The low coefficient for a wide first left entrance can always be
read from another requested group. No additional exit list is used.
-/
namespace Classification.General.Physical.Post

open Obstruction GroupTiming Launch

variable {r : Row} {D : Requests.Data} {i j g : Nat}

def next (r : Row) := nextGroup r.table

def second (r : Row) (i : Nat) := !(labels r.table 2 i).contains r.b

def needed (r : Row) (i : Nat) :=
  second r i || (decide (3 ≤ r.J) && !(labels r.table 3 i).contains r.b)

/-- The request at i concerns the group one step later. -/
def lower (r : Row) (D : Requests.Data) (i : Nat) :=
  needed r i && postWidth D (next r i) == 1 &&
    localFloor D (next r i) == D.C-1

/-- If block two deleted the dummy, its output needs a left
entrance wider than one cell. The second successor suffices for
any width. With only the first successor we must fit two cells. -/
def checkSite (r : Row) (D : Requests.Data) (i : Nat) : Bool :=
  let g := next r i
  (!second r i || lower r D (next r g) ||
    (lower r D g && localFloor D g == D.C)) &&
  (!needed r i || postWidth D g == 1 ||
    (postWidth D g == 3 && localFloor D g == D.C-1))

def rows := Requests.records.filter (fun p => decide (p.1.b ≤ 127))

def sites (r : Row) := (List.range r.groups).filter (needed r)

theorem checked : rows.all (fun p => (List.range p.1.groups).all (checkSite p.1 p.2)) =
    true := by decide +kernel

/-- Count distinct post-hold obligations, indexed by their predecessor.
Repeated uses at different blocks do not create new groups. -/
def widths := rows.flatMap fun p => (sites p.1).map fun i =>
  (postWidth p.2 (next p.1 i),localFloor p.2 (next p.1 i) == p.2.C)

theorem counts :
    rows.length = 400 ∧
    (rows.map (fun p => p.1.groups)).sum = 1278 ∧
    widths.length = 1123 ∧
    widths.count (1,true) = 689 ∧ widths.count (1,false) = 405 ∧
    widths.count (3,false) = 29 := by decide +kernel

theorem next_lt (hr : r ∈ Obstruction.rows) (i : Nat) : next r i < r.groups :=
  Nat.mod_lt _ (row_groups hr).1

theorem available (mem : (r,D) ∈ rows) (hi : i < r.groups) :
    checkSite r D i = true :=
  List.all_eq_true.mp (List.all_eq_true.mp checked _ mem) i (List.mem_range.mpr hi)

theorem short_or_lower (mem : (r,D) ∈ rows) (hi : i < r.groups)
    (del : second r i = true) :
    lower r D (next r (next r i)) = true ∨
      (lower r D (next r i) = true ∧ localFloor D (next r i) = D.C) := by
  have ok := available mem hi
  simp only [checkSite,del,Bool.not_true,Bool.false_or,Bool.and_eq_true,Bool.or_eq_true,
    beq_iff_eq] at ok
  exact ok.1

theorem width_options (mem : (r,D) ∈ rows) (hi : i < r.groups)
    (use : needed r i = true) :
    postWidth D (next r i) = 1 ∨
      (postWidth D (next r i) = 3 ∧ localFloor D (next r i) = D.C-1) := by
  have ok := available mem hi
  simp only [checkSite,use,Bool.not_true,Bool.false_or,Bool.and_eq_true,Bool.or_eq_true,
    beq_iff_eq] at ok
  exact ok.2

theorem needed_of_absent (range : 2 ≤ j) (top : j ≤ r.J)
    (missing : r.b ∉ labels r.table j i) : needed r i = true := by
  by_cases eq : j = 2
  · subst j
    simp [needed,second,missing]
  have eq' : labels r.table j i = labels r.table 3 i := by
    simp [labels,eq]
  rw [eq'] at missing
  simp [needed,show 3 ≤ r.J by omega,missing]

theorem no_cap (mem : (r,D) ∈ rows) : D.cap = none := by
  have upper : r.b ≤ 127 := of_decide_eq_true (List.mem_filter.mp mem).2
  have ok := Requests.record_covered (List.mem_filter.mp mem).1
  cases eq : D.cap with
  | none => rfl
  | some a =>
    have low : 128 ≤ r.b := (ok.broad a eq).1.1
    omega

end Classification.General.Physical.Post

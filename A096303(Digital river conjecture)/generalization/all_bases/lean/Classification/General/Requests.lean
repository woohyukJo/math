import Classification.General.MassData
import Classification.General.ObstructionData

/-!
FiniteEntrance §3. Match surviving groups with the time requests proved in
MassData. Bounds and speeds are input estimates. Their role in physical
motion, including the interpretation of a surviving speed label, is a
separate hypothesis.
-/

namespace Classification.General.Requests

open Obstruction Mass

/-- The first two fields key a record to its obstruction row. The remaining
    numerical estimates are in the original units and group order. Each
    pointer selects a request to compare, and cannot certify it by itself. -/
structure Data where
  b : Nat
  x : Nat
  C : Int
  cap : Option Int
  floor : List Int
  speed : List Nat
  width : List Nat
  pointers : List (List Nat)
  guardIndex : Nat

def Data.floorMin (d : Data) : Int := d.floor.min?.getD 0
def Data.speedMin (d : Data) : Int := (d.speed.min?.getD 0 : Nat)

/-- Six signed coordinates before transporting the differences to Nat. -/
structure Test where
  b : Nat
  p : Int
  h : Int
  u : Int
  v : Int
  w : Nat

def Test.request (t : Test) : Request :=
  ⟨t.b, t.p.toNat, t.h.toNat, t.u.toNat, t.v.toNat, t.w⟩

/-- Check before conversion so a negative difference can never be rounded
    up to zero by Int.toNat. -/
abbrev Test.Exact (t : Test) (q : Request) :=
  q.b = t.b ∧ (q.p : Int) = t.p ∧ (q.h : Int) = t.h ∧
  (q.u : Int) = t.u ∧ (q.v : Int) = t.v ∧ q.w = t.w

theorem Test.Exact.eq {t : Test} {q : Request} (h : t.Exact q) : t.request = q := by
  rcases h with ⟨hb, hp, hh, hu, hv, hw⟩
  simp [request, ← hb, ← hp, ← hh, ← hu, ← hv, ← hw]

/-- The guard for the common lower floor before the hold. -/
def guard (d : Data) : Test :=
  let gap := d.C-d.floorMin
  ⟨d.b, d.speedMin-d.C, gap, gap+2, gap+2, 2⟩

def live (r : Row) (j i : Nat) := entries (column r.table j) i

def labelMin (r : Row) (j i : Nat) := (live r j i).min?.getD 0

/-- Blocks zero and one use every group. Higher blocks use precisely the
    groups carrying a compatible chain to block two. -/
def Required (r : Row) (j i : Nat) : Prop :=
  j < r.J ∧ i < r.table.second.length ∧ (j < 2 ∨ ∃ a, Chain r.table j i a)

def needed (r : Row) (j i : Nat) : Bool :=
  decide (j < 2) || !(live r j i).isEmpty

def sites (r : Row) : List (Nat × Nat) :=
  (List.range r.J).flatMap fun j =>
    ((List.range r.table.second.length).filter (needed r j)).map fun i => (j, i)

/-- In the cap branch use common floors through block two, then raise
    the individual speed bound to the smallest surviving label. Only
    block J−1 of the latter regime uses the narrow arrival. -/
def normalized (r : Row) (d : Data) (j i : Nat) : Test :=
  let localFloor := d.floor[i]?.getD 0
  let common := d.cap.isSome && decide (j ≤ 2)
  let later := d.cap.isSome && decide (3 ≤ j)
  let floor := if common then d.floorMin else localFloor
  let post := if common then d.floorMin else d.floor[nextGroup r.table i]?.getD 0
  let cap := d.cap.getD localFloor
  let raw := d.speed[i]?.getD 0
  let speed : Int := if later then max raw (labelMin r j i) else raw
  let w := if j = 0 then 1 else if later && j == r.J-1 then 0 else d.width[i]?.getD 0
  let A := d.C+j
  ⟨r.b, speed-cap, cap-floor, A-floor, if j = 0 then A+2-floor else A-post, w⟩

/-- Shape and common size checks. All subtractions involving physical
    coefficients take place in Int. -/
abbrev Shape (r : Row) (d : Data) :=
  d.b = r.b ∧ d.x = r.x ∧ d.floor.length = r.table.second.length ∧
  d.speed.length = r.table.second.length ∧ d.width.length = r.table.second.length ∧
  4*d.floorMin ≥ -(r.b : Int) ∧ d.C ≤ ((r.b+2)/3 : Nat) ∧ d.speedMin ≥ d.C+3 ∧
  (r.b : Int)+d.floorMin-2 ≥ (min (r.b-2) ((r.b+1)/2+8) : Nat) ∧
  (r.J : Int)+d.C-d.floorMin+2 ≤ r.b

abbrev Broad (r : Row) (d : Data) (top : Int) :=
  let N := r.J-2
  let gap := d.C-d.floorMin
  128 ≤ r.b ∧ 1 ≤ N ∧ N ≤ r.table.second.length ∧ d.floorMin ≤ top ∧ top ≤ d.C ∧
  d.speedMin ≥ d.C+6 ∧ d.speedMin-d.floorMin > 2*gap+4 ∧
  2*gap+N+5 ≤ r.b ∧ 1000*(gap+N+1) < (139*r.b : Nat)

def shapeCheck (r : Row) (d : Data) : Bool :=
  decide (Shape r d) && d.floor.all (fun a => decide (a ≤ d.C)) &&
    match d.cap with
    | none => decide (r.b ≤ 127) && d.width.all (fun w => w == 1 || w == 3)
    | some top =>
      decide (Broad r d top) && d.floor.all (fun a => decide (a ≤ top)) &&
        d.width.all (fun w => w == 2) &&
        d.speed.all (fun v => decide ((v : Int) = d.speedMin))

/-- Use power-of-two skips to share prefixes of repeated lookups. The
    lookup theorem only needs membership, independently of the choice of
    splitting depth or of the proposed index. -/
def select : Nat → List Request → Nat → Option Request
  | 0, xs, i => xs[i]?
  | k+1, xs, i =>
    if i < 2^k then select k xs i else select k (xs.drop (2^k)) (i-2^k)

def sameRequest (t : Test) : Option Request → Bool
  | none => false
  | some q => decide (t.Exact q)

def supportRequests := supportCases.map ScalarCase.req

def guardCheck (d : Data) : Bool :=
  match d.cap with
  | none => true
  | some _ => sameRequest (guard d) (select 10 supportRequests d.guardIndex)

def siteCheck (r : Row) (d : Data) (j i : Nat) : Bool :=
  let idx := (d.pointers[j]?.getD [])[i]?
  sameRequest (normalized r d j i) (idx.bind (select 13 timingRequests))

def blockCheck (r : Row) (d : Data) (j : Nat) : Bool :=
  (List.range r.table.second.length).all fun i =>
    !needed r j i || siteCheck r d j i

def check (r : Row) (d : Data) : Bool :=
  shapeCheck r d && guardCheck d && (List.range r.J).all (blockCheck r d)

variable {r : Row} {d : Data} {j i : Nat}

theorem check_eq (r : Row) (d : Data) :
    check r d = (shapeCheck r d && guardCheck d &&
      (sites r).all fun p => siteCheck r d p.1 p.2) := by
  simp only [check, blockCheck, sites, List.all_flatMap, List.all_map,
    List.all_filter, Function.comp_def]
  rfl

theorem sites_iff (hr : r ∈ rows) : (j, i) ∈ sites r ↔ Required r j i := by
  have hneed : needed r j i = true ↔ j < 2 ∨ ∃ a, Chain r.table j i a := by
    rw [needed, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      List.isEmpty_eq_false_iff]
    by_cases h : j < 2
    · simp [h]
    · have hj : 2 ≤ j := by omega
      have ht := (row_first_empty hr).shape
      simp only [h, false_or]
      constructor
      · intro hn
        obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hn
        exact ⟨a, (mem_column_iff ht hj).mp ha⟩
      · rintro ⟨a, ha⟩
        exact List.ne_nil_of_mem ((mem_column_iff ht hj).mpr ha)
  simp only [sites, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    Prod.mk.injEq]
  constructor
  · rintro ⟨_, hj, _, ⟨hi, live'⟩, rfl, rfl⟩
    exact ⟨hj, hi, hneed.mp live'⟩
  · rintro ⟨hj, hi, live'⟩
    exact ⟨j, hj, i, ⟨hi, hneed.mpr live'⟩, rfl, rfl⟩

theorem select_mem {n : Nat} {xs : List Request} {q : Request}
    (hs : select n xs i = some q) : q ∈ xs := by
  induction n generalizing xs i with
  | zero => exact List.mem_of_getElem? hs
  | succ n ih =>
    rw [select] at hs
    split at hs
    · exact ih hs
    · exact List.mem_of_mem_drop (ih hs)

theorem match_sound {n : Nat} {xs : List Request} {t : Test}
    (h : sameRequest t (select n xs i) = true) : t.Exact t.request ∧ t.request ∈ xs := by
  cases hs : select n xs i with
  | none => simp [hs, sameRequest] at h
  | some q =>
    rw [hs, sameRequest, decide_eq_true_eq] at h
    rw [h.eq]
    exact ⟨h, select_mem hs⟩

structure Covered (r : Row) (d : Data) : Prop where
  shape : Shape r d
  floors : ∀ a ∈ d.floor, a ≤ d.C
  direct : d.cap = none → r.b ≤ 127 ∧ ∀ w ∈ d.width, w = 1 ∨ w = 3
  broad : ∀ top, d.cap = some top → Broad r d top ∧
    (∀ a ∈ d.floor, a ≤ top) ∧ (∀ w ∈ d.width, w = 2) ∧
    (∀ v ∈ d.speed, (v : Int) = d.speedMin) ∧
    (guard d).Exact (guard d).request ∧ (guard d).request ∈ supportRequests
  timing : ∀ j i, Required r j i →
    (normalized r d j i).Exact (normalized r d j i).request ∧
    (normalized r d j i).request ∈ timingRequests

theorem check_sound (hr : r ∈ rows) (ok : check r d = true) : Covered r d := by
  simp only [check_eq, shapeCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨shape, floors⟩, branch⟩, guardOk⟩, all⟩ := ok
  refine ⟨shape, floors, ?_, ?_, ?_⟩
  · intro hd
    simpa [hd] using branch
  · intro top hd
    simp only [hd, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      beq_iff_eq] at branch
    simp only [guardCheck, hd] at guardOk
    exact ⟨branch.1.1.1, branch.1.1.2, branch.1.2, branch.2, match_sound guardOk⟩
  · intro j i hp
    have h := all _ ((sites_iff hr).mpr hp)
    simp only [siteCheck] at h
    cases heq : (d.pointers[j]?.getD [])[i]? with
    | none => simp [heq, sameRequest] at h
    | some idx =>
      simp only [heq, Option.bind_some] at h
      exact match_sound h

theorem Covered.certified (h : Covered r d) (hs : Required r j i) :
    (∃ z, Scalar (normalized r d j i).request z) ∨
    (∃ cuts, Subdivision (normalized r d j i).request cuts) :=
  timing_certified (h.timing j i hs).2

theorem Covered.support (h : Covered r d) {top : Int} (hd : d.cap = some top) :
    ∃ z, Scalar (guard d).request z := by
  obtain ⟨s, hs, eq⟩ := List.mem_map.mp (h.broad top hd).2.2.2.2.2
  rw [← eq]
  exact ⟨s.z, supportCases_sound hs⟩

theorem Required.early (hr : r ∈ rows) (hj : j < 2) (hi : i < r.table.second.length) :
    Required r j i :=
  ⟨Nat.lt_of_lt_of_le hj (row_first_empty hr).start, hi, Or.inl hj⟩

theorem Required.survivor (hr : r ∈ rows) (hj : 2 ≤ j) (hlt : j < r.J)
    {a : Nat} (ha : a ∈ live r j i) : Required r j i := by
  have shape := (row_first_empty hr).shape
  have hi := lt_length_of_mem ha
  rw [length_column shape hj] at hi
  exact ⟨hlt, hi, Or.inr ⟨a, (mem_column_iff shape hj).mp ha⟩⟩

theorem labelMin_le {a : Nat} (ha : a ∈ live r j i) : labelMin r j i ≤ a := by
  unfold labelMin
  cases hmin : (live r j i).min? with
  | none => exact Nat.zero_le _
  | some n =>
    have bounds := (List.min?_eq_some_iff Nat.le_refl
      (fun a b => by rw [Nat.min_def]; split <;> simp)
      (fun _ _ _ => Nat.le_min)).mp hmin
    exact bounds.2 _ ha

theorem labelMin_mem {a : Nat} (ha : a ∈ live r j i) : labelMin r j i ∈ live r j i := by
  unfold labelMin
  cases hmin : (live r j i).min? with
  | none => exact False.elim (List.ne_nil_of_mem ha (List.min?_eq_none_iff.mp hmin))
  | some n =>
    exact ((List.min?_eq_some_iff Nat.le_refl
      (fun a b => by rw [Nat.min_def]; split <;> simp)
      (fun _ _ _ => Nat.le_min)).mp hmin).1

theorem keyed_unique {s : Row} (hr : r ∈ rows) (hs : s ∈ rows)
    (hb : r.b = s.b) (hx : r.x = s.x) : r = s := by
  have unique := keys_unique
  rw [List.Nodup, List.pairwise_map, List.pairwise_iff_getElem] at unique
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hs
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · exact False.elim (unique i j hi hj lt (Prod.ext hb hx))
  · subst j
    rfl
  · exact False.elim (unique j i hj hi gt (Prod.ext hb.symm hx.symm))

end Classification.General.Requests

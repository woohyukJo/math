import Classification.General.PeakInputs
import Classification.General.PeakSkipRotations
import Classification.General.GroupTiming

/-!
Match the optional peak payload to the original rows. This audit checks
all group indices, including the two rows where gcd(ℓ,b⁴) is smaller than
the full group count. The only unevaluated hypothesis in the reduction
is the conjunction of the short-word and rotation tests.
-/

namespace Classification.General.PeakBatch

open PeakWord Matched

abbrev Record := Obstruction.Row × Requests.Data
abbrev Job := List Reference × Entry

def jobs (ps : List Part) : List Job :=
  ps.flatMap fun p => p.entries.map fun e => (p.choices, e)

def fitsGroup (r : Obstruction.Row) (d : Requests.Data) (refs : List Reference)
    (e : Entry) (i : Nat) : Bool :=
  match e.refs[i % fourGroups r]? with
  | none => false
  | some k =>
    match refs[k]? with
    | none => false
    | some c => decide (c.b = r.b ∧ c.a ≤ 1 ∧ GroupTiming.localFloor d i - 1 ≤ c.a)

def fits (row : Record) (job : Job) : Bool :=
  decide (job.2.x = row.1.x ∧ job.2.ell = row.1.ell ∧
    job.2.refs.length = fourGroups row.1) &&
    (List.range row.1.groups).all (fitsGroup row.1 row.2 job.1 job.2)

def aligned (rs : List Record) (ps : List Part) : Bool :=
  decide (rs.length = (jobs ps).length) && (rs.zip (jobs ps)).all fun p => fits p.1 p.2

def Peaks (r : Obstruction.Row) (d : Requests.Data) : Prop :=
  ∀ i < r.groups, ∃ K, PeakAt r.b (GroupTiming.localFloor d i-1) K (Group r i)

variable {r : Obstruction.Row} {d : Requests.Data} {ps : List Part} {e : Entry}
  {refs : List Reference} {i : Nat}

theorem reference_eq (c : Reference) : c.check = referenceTests c.b c.a c.ref := rfl

theorem rotations_eq (c : Reference) (e : Entry) (g : Nat) :
    rotations c e g = skipRotations c.b e.x e.ell g c.a c.ref := rfl

/-- Both estimates follow from exactly the same finite words. The
bounded-start statement is stronger for small initial heights. -/
structure Detail (r : Obstruction.Row) (d : Requests.Data) (i : Nat) : Prop where
  small : SmallPeak r.b (GroupTiming.localFloor d i-1) (Group r i)
  high : PeakAt r.b (GroupTiming.localFloor d i-1) (2*r.b^21) (Group r i)

private theorem for_group (hr : r ∈ Obstruction.rows)
    (hx : e.x = r.x) (hℓ : e.ell = r.ell)
    (tested : refs.all Reference.check = true)
    (runs : e.refs.zipIdx.all (slot refs e) = true)
    (fit : fitsGroup r d refs e i = true) :
    Detail r d i := by
  unfold fitsGroup at fit
  cases idx : e.refs[i % fourGroups r]? with
  | none => simp [idx] at fit
  | some k =>
    cases chosen : refs[k]? with
    | none => simp [idx, chosen] at fit
    | some c =>
      simp only [idx, chosen, decide_eq_true_eq] at fit
      obtain ⟨hb, ha, le⟩ := fit
      have mem : (k, i % fourGroups r) ∈ e.refs.zipIdx := by
        apply List.mem_of_getElem? (i := i % fourGroups r)
        rw [List.getElem?_zipIdx, idx, Nat.zero_add]
        rfl
      have run := List.all_eq_true.mp runs _ mem
      have checks := List.all_eq_true.mp tested c (List.mem_of_getElem? chosen)
      rw [reference_eq, hb] at checks
      simp only [slot, chosen, rotations_eq, hb, hx, hℓ] at run
      have words := skipRotations_sound hr
        (referenceTests_sound (Obstruction.row_radix hr).1 ha checks) run
      have lift : Rotations r i c.a := by
        intro k hk same
        exact words k hk (by rw [Nat.mod_mod]; exact same)
      constructor
      · intro c p lo hi x cost span seg allow phase init
        exact lift.small_peak hr ha (Int.le_trans cost le) span seg allow phase init
      intro p lo hi x span seg allow phase
      exact lift.linear hr ha le span seg allow phase

theorem details {rs : List Record} (ok : aligned rs ps = true)
    (checked : ps.all Part.test = true) (hr : r ∈ Obstruction.rows) (mem : (r,d) ∈ rs) :
    ∀ i < r.groups, Detail r d i := by
  simp only [aligned, Bool.and_eq_true, decide_eq_true_eq] at ok
  have hit : (r,d) ∈ (rs.zip (jobs ps)).map Prod.fst := by
    rwa [List.map_fst_zip (Nat.le_of_eq ok.1)]
  obtain ⟨⟨u, job⟩, listed, eq⟩ := List.mem_map.mp hit
  change u = (r,d) at eq
  subst u
  obtain ⟨part, hp, hjob⟩ := List.mem_flatMap.mp (List.of_mem_zip listed).2
  obtain ⟨entry, he, rfl⟩ := List.mem_map.mp hjob
  have fit := List.all_eq_true.mp ok.2 _ listed
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at fit
  obtain ⟨tested, entries⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked part hp)
  intro i hi
  exact for_group hr fit.1.1 fit.1.2.1 tested (List.all_eq_true.mp entries entry he)
    (List.all_eq_true.mp fit.2 i (List.mem_range.mpr hi))

theorem of_aligned {rs : List Record} (ok : aligned rs ps = true)
    (checked : ps.all Part.test = true) (hr : r ∈ Obstruction.rows) (mem : (r,d) ∈ rs) :
    Peaks r d := fun i hi => ⟨_,(details ok checked hr mem i hi).high⟩

theorem roster : aligned Requests.records parts = true := by decide +kernel

/-- Counts distinguish the full groups from the four-digit slots. The
reference count includes repetitions at the boundaries between parts. -/
theorem roster_counts :
    (jobs parts).length = 1142 ∧
    (Requests.records.map (fun row => row.1.groups)).sum = 3896 ∧
    ((jobs parts).map (fun job => job.2.refs.length)).sum = 3864 ∧
    ((jobs parts).map (fun job => job.2.ell)).sum = 21568 ∧
    (parts.map (fun p => p.choices.length)).sum = 938 := by decide +kernel

theorem all_peaks_of_checked (checked : parts.all Part.test = true)
    (mem : (r,d) ∈ Requests.records) : Peaks r d :=
  of_aligned roster checked (List.of_mem_zip mem).1 mem

/-- Use the same data selected by the two keys in Requests.row_covered. -/
theorem peaks_by_key (checked : parts.all Part.test = true) (hr : r ∈ Obstruction.rows)
    (hd : d ∈ Requests.estimates) (hb : d.b = r.b) (hx : d.x = r.x) : Peaks r d := by
  rw [← Requests.records_estimates] at hd
  obtain ⟨⟨s, data⟩, mem, eq⟩ := List.mem_map.mp hd
  change data = d at eq
  subst data
  have shape := (Requests.record_covered mem).shape
  rw [Requests.keyed_unique hr (List.of_mem_zip mem).1 (hb.symm.trans shape.1)
    (hx.symm.trans shape.2.1)]
  exact all_peaks_of_checked checked mem

end Classification.General.PeakBatch

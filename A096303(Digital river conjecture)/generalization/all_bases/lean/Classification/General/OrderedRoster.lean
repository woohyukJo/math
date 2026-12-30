import Classification.General.OrderedDirect

/-!
Kernel audit of the correspondence with the timing records. The job
parameters are checked here independently of the proofs of their edge
inequalities. The remaining keys are explicit, and a full speed proof
still needs a separate argument at those keys.
-/

namespace Classification.General.OrderedCharge.Batch

def key (u : Record) := (u.1.b, u.1.x)

def other (u : Record) := decide (u.1.b ≤ 66) && missing.contains (key u)

def small (r : Obstruction.Row) := decide (r.b*r.ell ≤ 256)

def directRecords := Requests.records.filter fun u => !other u && small u.1
def largeRecords := Requests.records.filter fun u => !other u && !small u.1
def remaining := Requests.records.filter other

def groupCount (rs : List Record) := (rs.map (fun p => p.1.groups)).sum

theorem direct_aligned : aligned directRecords directJobs = true := by decide +kernel

theorem large_aligned : aligned largeRecords largeJobs = true := by decide +kernel

theorem direct_count : directRecords.length = 59 ∧ groupCount directRecords = 95 :=
  by decide +kernel

theorem large_count : largeRecords.length = 1038 ∧ groupCount largeRecords = 3679 :=
  by decide +kernel

theorem remaining_count : remaining.length = 45 ∧ groupCount remaining = 122 :=
  by decide +kernel

theorem remaining_keys : remaining.map key = missing := by decide +kernel

theorem missing_maximum : missing.all (fun key => decide (key.1 ≤ 66)) = true :=
  by decide +kernel

theorem not_missing {b x : Nat} (hb : 67 ≤ b) : (b,x) ∉ missing := by
  intro member
  have low : b ≤ 66 := of_decide_eq_true (List.all_eq_true.mp missing_maximum _ member)
  omega

theorem needed_count : directRecords.length + largeRecords.length = 1097 ∧
    groupCount directRecords + groupCount largeRecords = 3774 := by
  rw [direct_count.1, direct_count.2, large_count.1, large_count.2]
  decide

variable {r : Obstruction.Row} {d : Requests.Data}

theorem other_iff :
    other (r,d) = true ↔ (r.b,r.x) ∈ missing := by
  constructor
  · intro h
    exact List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp h).2
  · intro h
    have hb := List.all_eq_true.mp missing_maximum _ h
    exact Bool.and_eq_true_iff.mpr ⟨hb, List.contains_iff_mem.mpr h⟩

theorem partition (hr : (r,d) ∈ Requests.records) :
    (r,d) ∈ directRecords ∨ (r,d) ∈ largeRecords ∨ (r,d) ∈ remaining := by
  by_cases miss : other (r,d) = true
  · exact Or.inr (Or.inr (List.mem_filter.mpr ⟨hr, miss⟩))
  by_cases size : small r = true
  · exact Or.inl (List.mem_filter.mpr ⟨hr, by simp [miss, size]⟩)
  · exact Or.inr (Or.inl (List.mem_filter.mpr ⟨hr, by simp [miss, size]⟩))

theorem of_direct (checked : Verified directJobs) (mem : (r,d) ∈ directRecords) :
    Speeds r d :=
  of_aligned direct_aligned checked (row_mem (List.mem_filter.mp mem).1) mem

/-- Unconditional kernel-checked result for the small tables. -/
theorem kernel_speed (mem : (r,d) ∈ directRecords) : Speeds r d :=
  of_direct directJobs_verified mem

/-- Base and representative suffice to select a record without looking
    up its ordinal in the generated tables. -/
theorem identified (hr : r ∈ Obstruction.rows) (hd : d ∈ Requests.estimates)
    (hb : d.b = r.b) (hx : d.x = r.x) : (r,d) ∈ Requests.records := by
  rw [← Requests.records_estimates] at hd
  obtain ⟨⟨s, e⟩, mem, eq⟩ := List.mem_map.mp hd
  change e = d at eq
  subst e
  have shape := (Requests.record_covered mem).shape
  rw [Requests.keyed_unique hr (row_mem mem) (hb.symm.trans shape.1)
    (hx.symm.trans shape.2.1)]
  exact mem

theorem kernel_of_keys (hr : r ∈ Obstruction.rows) (hd : d ∈ Requests.estimates)
    (hb : d.b = r.b) (hx : d.x = r.x) (eligible : (r.b,r.x) ∉ missing)
    (size : r.b*r.ell ≤ 256) : Speeds r d := by
  have left : ¬ other (r,d) = true := fun h => eligible (other_iff.mp h)
  exact kernel_speed (List.mem_filter.mpr
    ⟨identified hr hd hb hx, by simp [left, small, size]⟩)

theorem of_large (checked : Verified largeJobs) (mem : (r,d) ∈ largeRecords) :
    Speeds r d :=
  of_aligned large_aligned checked (row_mem (List.mem_filter.mp mem).1) mem

theorem outside (directOK : Verified directJobs) (largeOK : Verified largeJobs)
    (mem : (r,d) ∈ Requests.records) (listed : (r.b,r.x) ∉ missing) : Speeds r d := by
  rcases partition mem with kernel | big | rem
  · exact of_direct directOK kernel
  · exact of_large largeOK big
  · exact False.elim (listed (other_iff.mp (List.mem_filter.mp rem).2))

theorem combine (directOK : Verified directJobs) (largeOK : Verified largeJobs)
    (rest : ∀ r d, (r,d) ∈ remaining → Speeds r d) (mem : (r,d) ∈ Requests.records) :
    Speeds r d := by
  rcases partition mem with kernel | big | rem
  · exact of_direct directOK kernel
  · exact of_large largeOK big
  · exact rest r d rem

end Classification.General.OrderedCharge.Batch

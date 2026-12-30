import Classification.General.OrderedRoster
import Classification.Native.OrderedPart1
import Classification.Native.OrderedPart2
import Classification.Native.OrderedPart3
import Classification.Native.OrderedPart4

/-!
The large-table aggregate depends on per-row native decisions. The
small-table proofs, row classification and general comparison argument
are independently available from Classification.General.OrderedRoster.
-/

namespace Classification.Native.OrderedCharge

open General General.OrderedCharge General.OrderedCharge.Batch

theorem largeJobs_verified : Verified largeJobs :=
  Batch.append (Batch.append (Batch.append large1_verified large2_verified)
    large3_verified) large4_verified

variable {r : Obstruction.Row} {d : Requests.Data}

theorem large_speed (mem : (r,d) ∈ largeRecords) : Speeds r d :=
  of_large largeJobs_verified mem

/-- The 1,097 covered rows supply all 3,774 corresponding group bounds. -/
theorem covered (mem : (r,d) ∈ Requests.records) (key : (r.b,r.x) ∉ Batch.missing) :
    Speeds r d :=
  outside directJobs_verified largeJobs_verified mem key

theorem covered_key (hr : r ∈ Obstruction.rows) (hd : d ∈ Requests.estimates)
    (hb : d.b = r.b) (hx : d.x = r.x) (key : (r.b,r.x) ∉ Batch.missing) : Speeds r d :=
  covered (identified hr hd hb hx) key

theorem from67 (mem : (r,d) ∈ Requests.records) (hb : 67 ≤ r.b) : Speeds r d :=
  covered mem (not_missing hb)

theorem row_speed (hr : r ∈ Obstruction.rows) (key : (r.b,r.x) ∉ Batch.missing) :
    ∃ d ∈ Requests.estimates, Requests.Covered r d ∧ Speeds r d := by
  obtain ⟨data, hd, ok⟩ := Requests.row_covered hr
  exact ⟨data, hd, ok, covered_key hr hd ok.shape.1 ok.shape.2.1 key⟩

theorem reduction (rest : ∀ r d, (r,d) ∈ remaining → Speeds r d)
    (mem : (r,d) ∈ Requests.records) : Speeds r d :=
  combine directJobs_verified largeJobs_verified rest mem

end Classification.Native.OrderedCharge

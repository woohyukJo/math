import Classification.General.PreLocation
import Classification.General.PrePresence

/-!
All observations in the pre-hold interval follow from the timing
records and the small-height fast comparison. The remaining questions
are the failed fast windows and height selection for an early release.
-/
namespace Classification.General.Physical.Pre
open GroupTiming SiteTiming Matched OrderedCharge.Batch LinePortion

variable {r : Obstruction.Row} {D : Requests.Data}
  {i b e m α h j q : Nat}

theorem clocks (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b)
    (peak : PeakBatch.Peaks r D) (speed : Speeds r D) : Clocks r D := by
  have hr := (List.of_mem_zip mem).1
  have top := (Obstruction.row_radix hr).2.1
  intro i hi _
  obtain ⟨K,data⟩ := estimates mem hb peak speed hi
  have lo := data.low
  have floor := data.band
  have gap := data.gap
  exact PreTerminal.ends hb top data.span (by omega) (by omega) data.high
    (fun _ hk => rotates_group hr hk i) data.peak data.price

theorem cap_checked : WideWitness.broad.all (fun z => z.2.cap == some z.2.C) = true :=
  by decide +kernel

theorem cap_eq (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b) (i : Nat) :
    cap D i = D.C := by
  have broad : (r,D) ∈ WideWitness.broad := List.mem_filter.mpr ⟨mem,decide_eq_true hb⟩
  have exactCap : D.cap = some D.C := eq_of_beq (List.all_eq_true.mp cap_checked _ broad)
  rw [cap,exactCap]
  rfl

/-- Only an actual first unit line below C can require release.
If there is no such line the narrow calculation covers the group. -/
theorem active_unit (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b)
    (peak : PeakBatch.Peaks r D) (hi : i < r.groups)
    (start : j ≤ q) (early : unitAt r D i < D.C+j-q) :
    Realizes r.b (unitAt r D i) 0 (Group r i) ∧
      ∀ c, Realizes r.b c 0 (Group r i) → unitAt r D i ≤ c := by
  refine ⟨?_,(canonical mem peak).valid i hi⟩
  exact (unit_spec (Requests.record_covered mem) hi).2.2.2.resolve_left
    (by rw [cap_eq mem hb];omega)

structure OpenRow (r : Obstruction.Row) (D : Requests.Data) (e m : Nat) : Prop where
  fast : Windows r D
  release : Places r D e m (FreeHeight r D)

def OpenBase (b e m : Nat) : Prop :=
  ∀ r D, (r,D) ∈ Requests.records → r.b = b → OpenRow r D e m

theorem OpenRow.needed (row : OpenRow r D e m) (mem : (r,D) ∈ Requests.records)
    (hb : 128 ≤ r.b) (peak : PeakBatch.Peaks r D) (speed : Speeds r D) : Needed r D e m :=
  ⟨row.fast,(clocks mem hb peak speed).reduce mem hb peak speed row.release⟩

theorem OpenBase.inputs (source : OpenBase b e m) (hb : 128 ≤ b)
    (inverses : PreInv.checked = true)
    (peak : ∀ r D, (r,D) ∈ Requests.records → PeakBatch.Peaks r D)
    (speeds : ∀ r D, (r,D) ∈ Requests.records → Speeds r D) : Inputs b e m := by
  intro r D mem key
  have base : 128 ≤ r.b := by omega
  exact ((source r D mem key).needed mem base (peak _ _ mem) (speeds _ _ mem)).remaining
    mem base (peak _ _ mem) (speeds _ _ mem) inverses

end Classification.General.Physical.Pre

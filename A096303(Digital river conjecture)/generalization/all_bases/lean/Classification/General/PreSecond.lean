import Classification.General.PreMesh
import Classification.General.PreNext
import Classification.General.PreTrack
import Classification.General.PreFourthShort

/-!
The signed table one price higher is available whenever the
first-price list has a hit. The only remaining fast implication
compares two single-valued tables. Both are internal to one group.
-/
namespace Classification.General.Physical.Pre

open Matched OrderedCharge.Batch PreTerminal

variable {r : Obstruction.Row} {D : Requests.Data} {i a L U N : Nat}
  {P : Mark → Prop}

theorem estimates_short (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b)
    (peaks : PeakBatch.Peaks r D) (speed : Speeds r D)
    (hi : i < r.groups) (pass : Pass r D i) :
    ∃ K, PreShort.Input r.b (fastAt r D i) K D.floorMin (Group r i) := by
  have hr := row_mem mem
  obtain ⟨K,c⟩ := estimates mem hb peaks speed hi
  have := (speed_ceiling mem hb hi).1
  have := PreTail.low_bound (by omega : 3 ≤ r.b)
  have := c.gap
  have := c.band
  exact ⟨K,hb,(Obstruction.row_radix hr).2.1,c.low,by omega,by omega,c.span,c.peak,
    c.price,fun _ hk => rotates_group hr hk i,pass⟩

theorem short_image (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b)
    (peaks : PeakBatch.Peaks r D) (speed : Speeds r D)
    (hi : i < r.groups) (pass : Pass r D i) :
    ∃ B N, ∀ l ≥ N, ∃ xs : List Nat, xs.length ≤ B ∧
      PreFourth.Short r.b l (fastAt r D i) (Group r i) xs := by
  obtain ⟨K,src⟩ := estimates_short mem hb peaks speed hi pass
  exact PreFourth.short src

theorem next_lower (verified : Verified largeJobs)
    (checked : PeakBatch.parts.all PeakBatch.Part.test = true)
    (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b)
    (speed : Speeds r D) (idx : i < r.groups) (fail : ¬Pass r D i)
    (records : FastRecords r D i (fastAt r D i) L U N P)
    (fee : fastAt r D i+1 ≤ a) (limit : a ≤ fastAt r D i+r.b) :
    ∃ H, ∀ h ≥ H, PreFourth.Lower r.b a (Group r i) h := by
  have hr := row_mem mem
  have low := (fast_spec speed idx).1
  have := local_speed mem hb idx
  have := (room mem hb).1
  have price := (first_of_failure mem hb speed (high_pass hr hb) idx fail).1
  have := PreTail.low_bound (by omega : 3 ≤ r.b)
  exact PreTrack.lower hr hb (by omega) (by omega) fee limit
    (PreMesh.from_failure verified checked mem hb speed idx fail records)

theorem next_table (verified : Verified largeJobs)
    (checked : PeakBatch.parts.all PeakBatch.Part.test = true)
    (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b)
    (speed : Speeds r D) (rates : PreInner.Rates r.b)
    (idx : i < r.groups) (fail : ¬ Pass r D i)
    (records : FastRecords r D i (fastAt r D i) L U N P) :
    LastList r i (fastAt r D i+1) ∨
      ∃ T W M Q, PreNext.Table r i (fastAt r D i+1) T W M Q := by
  have hr := row_mem mem
  have top := (Obstruction.row_radix hr).2.1
  have upper := (first_of_failure mem hb speed (high_pass hr hb) idx fail).1
  have half := PreTail.low_bound (by omega : 3 ≤ r.b)
  have price : (↑(fastAt r D i+1:Nat) : Int) ≤ PreInner.price r.b := by
    unfold PreInner.price
    omega
  obtain ⟨H,lower⟩ := next_lower (a:=fastAt r D i+1) verified checked mem hb speed idx fail
    records (Nat.le_refl _) (by omega)
  exact PreNext.table hr hb i (rates.coarse hb top price)
    ⟨H,fun n u => PreFourth.Lower.small (lower n u)⟩

/-- This is the passage assertion for two synchronized tables. The
bounds on the prices and the first hit are furnished by the reduction. -/
def TransferTables (r : Obstruction.Row) (D : Requests.Data) :=
  ∀ i < r.groups, First r i (fastAt r D i) → fastAt r D i ≤ PreTail.low r+2 →
    ∀ L U N P, FastRecords r D i (fastAt r D i) L U N P →
    ∀ T W M Q, PreNext.Table r i (fastAt r D i+1) T W M Q → Pass r D i

theorem TransferTables.next (src : TransferTables r D) (verified : Verified largeJobs)
    (checked : PeakBatch.parts.all PeakBatch.Part.test = true)
    (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b)
    (speed : Speeds r D) (rates : PreInner.Rates r.b) : NextPrice r D := by
  intro i hi fail first _ L U N P records
  rcases next_table verified checked mem hb speed rates hi fail records with done|paired
  · exact done
  obtain ⟨T,W,M,Q,table⟩ := paired
  have cap := (first_of_failure mem hb speed (high_pass (row_mem mem) hb) hi fail).1
  exact False.elim (fail (src i hi first cap L U N P records T W M Q table))

end Classification.General.Physical.Pre

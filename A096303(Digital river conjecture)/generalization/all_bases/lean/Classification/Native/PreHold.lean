import Classification.General.PreOuter
import Classification.General.PrePricesSelect
import Classification.General.PreBridgeHit
import Classification.Native.CommonExit
import Classification.Native.PreInvData

/-!
The proof through 127 is independent of this reduction. For the
remaining timing rows the native data provide all numerical inputs
to the two observations, the inverse check and the local inner exit.
The remaining hypothesis concerns only the fast comparison.
-/
namespace Classification.Native

open General General.Physical

variable {r : Obstruction.Row} {D : Requests.Data} {b e m α : Nat}

theorem last_clocks (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b) :
    ∃ H, ∀ h ≥ H, ∀ i < r.groups, Pre.Pass r D i → Pre.Located r D h i := by
  have peaks := Peak.all_peaks mem
  have speed := Block.all_speeds mem
  exact (Pre.clocks mem hb peaks speed).located mem hb peaks speed

theorem from_windows_and_release (hb : 128 ≤ b) (top : b ≤ 256) (factor : b-1=2^α*m)
    (odd : m%2=1) (src : Pre.OpenBase b e m) : ExactCycles b m e :=
  from_pre_hold hb top factor odd (src.inputs hb PreInv.tested
    (fun _ _ mem => Peak.all_peaks mem) (fun _ _ mem => Block.all_speeds mem))

theorem inner_law (hb : 128 ≤ b) (top : b ≤ 256)
    (factor : b-1=2^α*m) (odd : m%2=1) :
    ∃ T W, LocalExitLaw b m T W (PreInner.denominator b) (PreInner.price b) :=
  PreInner.finite hb top factor odd (Nat.le_refl _)
    (fun _ _ mem _ => Peak.all_peaks mem) (fun _ _ mem _ => Block.all_speeds mem)

/-- Every comparison hypothesis here is independent of the drift. -/
theorem from_local_comparisons (hb : 128 ≤ b) (top : b ≤ 256)
    (factor : b-1=2^α*m) (odd : m%2=1) (src : Pre.LocalComparisons b) :
    ∀ e, ExactCycles b m e := by
  have peaks : ∀ r D, (r,D) ∈ Requests.records → r.b=b → PeakBatch.Peaks r D :=
    fun _ _ mem _ => Peak.all_peaks mem
  have speed : ∀ r D, (r,D) ∈ Requests.records → r.b=b → OrderedCharge.Batch.Speeds r D :=
    fun _ _ mem _ => Block.all_speeds mem
  have ready := src.ready hb WideWitness.tested peaks speed
  intro e
  exact from_windows_and_release hb top factor odd (ready.source hb top factor odd peaks speed)

/-- The short comparison words at all phases come entirely from
the ordered lower-bound and peak certificates already used above. -/
theorem mesh {i L U N : Nat} {P : PreTerminal.Mark → Prop}
    (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b)
    (idx : i < r.groups) (fail : ¬ Pre.Pass r D i)
    (records : Pre.FastRecords r D i (Pre.fastAt r D i) L U N P) :
    PreMesh.Words r.b (Pre.fastAt r D i) (Matched.Group r i) :=
  PreMesh.from_failure OrderedCharge.largeJobs_verified Peak.checked mem hb
    (Block.all_speeds mem) idx fail records

theorem short_image (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b)
    {i : Nat} (idx : i < r.groups) (pass : Pre.Pass r D i) :
    ∃ B N, ∀ l ≥ N, ∃ xs : List Nat, xs.length ≤ B ∧
      PreFourth.Short r.b l (Pre.fastAt r D i) (Matched.Group r i) xs :=
  Pre.short_image mem hb (Peak.all_peaks mem) (Block.all_speeds mem) idx pass

theorem from_two_tables (hb : 128 ≤ b) (top : b ≤ 256)
    (factor : b-1=2^α*m) (odd : m%2=1)
    (src : ∀ r D, (r,D) ∈ Requests.records → r.b=b →
      Pre.TransferTables r D ∧ Pre.SparseStarts r D ∧ Pre.FiniteEnd r D) :
    ∀ e, ExactCycles b m e := by
  apply from_local_comparisons hb top factor odd
  intro r D mem key
  obtain ⟨cross,localData,ends⟩ := src r D mem key
  have rates := PreInner.rates_of_records hb top (fun _ _ h _ => Peak.all_peaks h)
    (fun _ _ h _ => Block.all_speeds h)
  subst b
  exact ⟨cross.next OrderedCharge.largeJobs_verified Peak.checked mem hb
    (Block.all_speeds mem) rates,localData,ends⟩

theorem final_image (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b) : Pre.FiniteEnd r D :=
  Pre.Outer.finite_end mem hb (Peak.all_peaks mem) (Block.all_speeds mem)

/-- The inner exit, the last-reset image and the first and second
comparison tables have already been supplied. -/
theorem from_programs (hb : 128 ≤ b) (top : b ≤ 256)
    (factor : b-1=2^α*m) (odd : m%2=1)
    (src : ∀ r D, (r,D) ∈ Requests.records → r.b=b →
      PreFast.Programs r D ∧ Pre.SparseStarts r D) : ∀ e, ExactCycles b m e := by
  apply from_two_tables hb top factor odd
  intro r D mem key
  have base : 128 ≤ r.b := by omega
  obtain ⟨programs,starts⟩ := src r D mem key
  exact ⟨PreFast.transfer WideWitness.tested OrderedCharge.largeJobs_verified Peak.checked
    mem base (Peak.all_peaks mem) (Block.all_speeds mem) programs,starts,final_image mem base⟩

/-- Intermediate reduction to the image condition and fast programs. -/
theorem from_images (hb : 128 ≤ b) (top : b ≤ 256)
    (factor : b-1=2^α*m) (odd : m%2=1)
    (src : ∀ r D, (r,D) ∈ Requests.records → r.b=b →
      PreFast.Programs r D ∧ PreNearby.Images r D) : ∀ e, ExactCycles b m e := by
  apply from_programs hb top factor odd
  intro r D mem key
  obtain ⟨programs,images⟩ := src r D mem key
  exact ⟨programs,PreNearby.sparse mem (by omega) images⟩

theorem unit_images (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b) :
    PreNearby.Images r D :=
  PreBridge.images mem hb (Peak.all_peaks mem) (Block.all_speeds mem)

/-- The unit launches and the last reset have been supplied for every row. -/
theorem from_fast (hb : 128 ≤ b) (top : b ≤ 256)
    (factor : b-1=2^α*m) (odd : m%2=1)
    (src : ∀ r D, (r,D) ∈ Requests.records → r.b=b → PreFast.Programs r D) :
    ∀ e, ExactCycles b m e := by
  apply from_images hb top factor odd
  intro r D mem key
  exact ⟨src r D mem key,unit_images mem (by omega)⟩

/-- Only the choice of a synchronizing four-word window remains. -/
theorem from_four (hb : 128 ≤ b) (top : b ≤ 256)
    (factor : b-1=2^α*m) (odd : m%2=1)
    (src : ∀ r D, (r,D) ∈ Requests.records → r.b=b → PreFast.Four r D) :
    ∀ e, ExactCycles b m e := by
  apply from_fast hb top factor odd
  intro r D mem key
  exact PreFast.programs OrderedCharge.largeJobs_verified Peak.checked mem (by omega)
    (Block.all_speeds mem) (src r D mem key)

/-- The remaining selection uses one late reset and one local signed comparison. -/
theorem from_selection (hb : 128 ≤ b) (top : b ≤ 256)
    (factor : b-1=2^α*m) (odd : m%2=1)
    (src : ∀ r D, (r,D) ∈ Requests.records → r.b=b → PreFast.Windows r D) :
    ∀ e, ExactCycles b m e := by
  apply from_four hb top factor odd
  intro r D mem key
  exact PreFast.four OrderedCharge.largeJobs_verified Peak.checked mem (by omega)
    (Peak.all_peaks mem) (Block.all_speeds mem) (src r D mem key)

/-- The height packing, both price lists, and the outer failures have
been accounted for. Only agreement on the inner intervals remains. -/
theorem from_intervals (hb : 128 ≤ b) (top : b ≤ 256)
    (factor : b-1=2^α*m) (odd : m%2=1)
    (src : ∀ r D, (r,D) ∈ Requests.records → r.b=b → PreFast.Prices.Intervals r D) :
    ∀ e, ExactCycles b m e := by
  apply from_selection hb top factor odd
  intro r D mem key
  exact PreFast.Prices.windows mem (by omega) (Block.all_speeds mem) (src r D mem key)

end Classification.Native

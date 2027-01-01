import Classification.General.PreLocal
import Classification.Native.CommonExit
import Classification.Native.PreInvData

/-!
The proof through 127 is independent of this reduction. For the
remaining timing rows the native data provide all numerical inputs
to the two observations, the inverse check and the local inner exit.
The remaining statements involve comparisons on one row only.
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

end Classification.Native

import Classification.General.PreUnitDelayCap
import Classification.General.PreUnitDelayIterate

/-!
UnitWeights §3 on the broad rows. The strict endpoint test applies
on every subinterval of the power annulus, hence also to every peak.
The delayed estimate at zero width uses the original quadratic delay.
-/
namespace Classification.General.PreUnitDelay

open Matched Physical.Pre GroupTiming OrderedCharge.Batch

variable {r : Obstruction.Row} {D : Requests.Data} {i : Nat}

theorem bound (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b)
    (peaks : PeakBatch.Peaks r D) (prices : Speeds r D) (hi : i < r.groups) :
    ∃ N, ∀ k ≥ N, ∀ {lo hi : Nat} {x : Nat → Nat} {p : Int},
      r.b^k ≤ lo → lo ≤ hi → hi ≤ r.b^(k+1) →
      x lo ≤ (max 1 (extra r D i)+1)*r.b^(k-1) →
      ExactPortion r.b (unitAt r D i) lo hi x → Group r i p →
      PortionPhase r.b (unitAt r D i) lo hi x p →
      x hi < (max 1 (extra r D i)+1)*r.b^k := by
  obtain ⟨N,src⟩ := local_steps mem hb peaks prices hi
  have fit := (bounds mem hb hi).1
  refine ⟨N+1,?_⟩
  rintro (_|k) hk
  · omega
  intro lo last x p start order stop init seg ok phase
  rw [Nat.succ_sub_one] at init
  exact src k (by omega) start order stop
    (Nat.le_trans init (Nat.mul_le_mul_right _ fit)) seg ok phase

/-- A single onset factor suffices for arbitrary later starts, even
when the time horizon includes many different powers. -/
theorem delayed (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b)
    (peaks : PeakBatch.Peaks r D) (prices : Speeds r D) (hi : i < r.groups) :
    ∃ U, Delayed r.b (unitAt r D i) (Group r i) (max 1 (extra r D i)+1) U := by
  obtain ⟨N,src⟩ := local_steps mem hb peaks prices hi
  exact ⟨_,iterate (by omega) (bounds mem hb hi).1 src⟩

/-- With zero gap there is no full-cell allowance in the delayed
bound. For positive gap the affine part can be taken to be zero. -/
theorem pace (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b)
    (peaks : PeakBatch.Peaks r D) (prices : Speeds r D) (hi : i < r.groups) :
    ∃ U L, CutGap.Pace r.b (unitAt r D i) (Group r i) U L
      (if extra r D i=0 then 0 else extra r D i+1) := by
  by_cases zero : extra r D i=0
  · rw [if_pos zero]
    have cov := Requests.record_covered mem
    have hr := (List.of_mem_zip mem).1
    have src := unit_spec cov hi
    have eq : unitAt r D i = localFloor D i := by
      unfold extra at zero
      have := src.1
      omega
    have upper := Int.le_trans src.2.1 (SiteTiming.cap_le cov hi)
    have maxPrice : D.C ≤ ↑((r.b+2)/3 : Nat) := cov.shape.2.2.2.2.2.2.1
    obtain ⟨K,peak⟩ := peaks i hi
    have linear : LinearPeak r.b (localFloor D i) K (Group r i) := linear_of_top hr peak
    rw [eq]
    obtain ⟨U,L,wait⟩ := CutGap.delay (by omega) linear
      (fun _ hk => rotates_group hr hk _) (by omega)
    exact ⟨U,L,wait.pace⟩
  obtain ⟨U,limit⟩ := delayed mem hb peaks prices hi
  rw [if_neg zero,← Nat.max_eq_right (by omega : 1 ≤ extra r D i)]
  exact ⟨U,0,limit.pace⟩

end Classification.General.PreUnitDelay

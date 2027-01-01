import Classification.General.PreFastFamily
import Classification.General.PreTowerBack
import Classification.General.PreSecond

/-! Final assembly of FixedFastTransfer §4. The sole program
hypothesis is the affine family of translated values from §§1–3.
The two actual synchronized tables supply the input to that family. -/
namespace Classification.General.PreFast
open Matched Physical.Pre
open PreTerminal (Mark)

variable {r : Obstruction.Row} {D : Requests.Data} {g i N L U : Nat} {P : Mark → Prop}

theorem ready_from {R₀ : Nat} (hr : PreTag.Tower r R₀) (hb : 128 ≤ r.b)
    (data : FastRecords r D i g L U N P)
    (alive : Live r.b g (Group r i)) (law : Families r.b g (Group r i)) :
    Ready r.b g N P (Group r i) := by
  obtain ⟨M,all⟩ := all_sources hr hb data alive law
  obtain ⟨H,family⟩ := law
  refine ⟨M+H+N+8+R₀,?_⟩
  intro π x ok path big
  obtain ⟨A,size,eq,map⟩ := family (x 1) (by omega) π ok
  have dv : r.b-1 ∣ A+x 1 := by
    have norm := path.initial
    simp only [Chart.Normal,Chart.phase,show (2:Int)^1=2 by decide] at norm
    have sum := Int.dvd_add
      (Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp eq))
      (Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp norm))
    rw [show (A:Int)-((g:Int)-2-2*π)+(↑(x 1)-↑(1:Nat)+↑g-1-2*π)=↑(A+x 1:Nat)
      by omega] at sum
    have mod := Int.emod_eq_zero_of_dvd sum
    rw [← Int.ofNat_emod] at mod
    exact Nat.dvd_of_mod_eq_zero (by omega)
  obtain ⟨k,key⟩ := dv
  have large : 4*x 1 ≤ k := Nat.le_of_mul_le_mul_left
    (by omega : (r.b-1)*(4*x 1) ≤ (r.b-1)*k) (by omega)
  obtain ⟨p,allowed,tag⟩ := hr.retreat ok
    (hr.divides (by omega : R₀ ≤ k))
  obtain ⟨lo,y,source,attached⟩ := all k (by omega) p allowed
  exact feedback data (by omega : N ≤ k) ok path
    (Nat.le_trans (by omega : x 1 ≤ k) (entry _ _ _ (by omega)))
    (map k (x 1) (Nat.le_refl _) (by omega) key.symm) allowed tag source attached

theorem ready (hr : r ∈ Obstruction.rows) (hb : 128 ≤ r.b)
    (data : FastRecords r D i g L U N P)
    (alive : Live r.b g (Group r i)) (law : Families r.b g (Group r i)) :
    Ready r.b g N P (Group r i) := ready_from (PreTag.checked hr) hb data alive law

/-- Remaining geometric input. The programs supply a single affine
family at each large scale and prescribed terminal parameter. -/
def Programs (r : Obstruction.Row) (D : Requests.Data) : Prop :=
  ∀ i < r.groups, ¬Pass r D i → First r i (fastAt r D i) →
  fastAt r D i ≤ PreTail.low r+2 → ∀ L U N P, FastRecords r D i (fastAt r D i) L U N P →
  ∀ T W M Q, PreNext.Table r i (fastAt r D i+1) T W M Q →
  (∃ H, ∀ k ≥ H, Merges r.b (fastAt r D i+1) (Group r i) k) →
  Families r.b (fastAt r D i) (Group r i)

open OrderedCharge.Batch

theorem transfer (tests : WideWitness.jobs.all WideWitness.test=true)
    (verified : Verified largeJobs) (checked : PeakBatch.parts.all PeakBatch.Part.test=true)
    (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b)
    (peaks : PeakBatch.Peaks r D) (speed : Speeds r D) (programs : Programs r D) :
    TransferTables r D := by
  intro i hi first upper L U N P data T W M Q table
  apply Classical.byContradiction
  intro fail
  have hr := (List.of_mem_zip mem).1
  obtain ⟨K,c⟩ := estimates mem hb peaks speed hi
  have := c.band
  have := c.low
  have := c.gap
  have := PreTail.low_bound (by omega : 3 ≤ r.b)
  have fee : D.C ≤ ↑(fastAt r D i) := by omega
  have cap : fastAt r D i+1 ≤ r.b := by omega
  have lower := next_lower (a:=fastAt r D i+1) verified checked mem hb speed hi fail
    data (Nat.le_refl _) (by omega)
  have common := ordinary hr hb c.span cap c.peak first.2 table lower
  have law := programs i hi fail first upper L U N P data T W M Q table common
  exact fail (ready_fast tests mem hb fee data
    (ready hr hb data (live tests mem hb fee (by omega)) law))

end Classification.General.PreFast

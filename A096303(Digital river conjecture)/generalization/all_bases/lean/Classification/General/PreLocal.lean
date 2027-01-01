import Classification.General.PreSelect
import Classification.General.PreMiss
import Classification.General.PreUnitLift

/-!
Separate the local comparison questions entirely from the actual
drift. At the first fast price a failure with no full zero-lead list
has a unique mark per tag, at least one hit, and at least one mark
which is not a zero-lead hit.
-/
namespace Classification.General.Physical.Pre

open OrderedCharge.Batch Matched LinePortion PreTerminal PreTag

variable {r : Obstruction.Row} {D : Requests.Data} {i b m e α : Nat}

structure FastRecords (r : Obstruction.Row) (D : Requests.Data) (i a L U N : Nat)
    (P : Mark → Prop) : Prop where
  stage : ∀ k ≥ N, Stage r.b a D.floorMin (Group r i) L U k
  fixed : Fixed r.b a (Group r i) L U N P
  single : Single r.b a P
  other : ∃ c, P c ∧ ¬ Zero c
  hit : ∃ c, P c ∧ c.miss=0
  tags : ∀ j, j%r.groups=i → ∃ c, Fiber r a P j c

def NextPrice (r : Obstruction.Row) (D : Requests.Data) :=
  ∀ i < r.groups, ¬ Pass r D i → First r i (fastAt r D i) →
    ¬ LastList r i (fastAt r D i) →
    ∀ L U N P, FastRecords r D i (fastAt r D i) L U N P → LastList r i (fastAt r D i+1)

def SparseStarts (r : Obstruction.Row) (D : Requests.Data) :=
  ∀ i < r.groups, Realizes r.b (unitAt r D i) 0 (Group r i) →
    ∀ m : Nat, unitAt r D i+m < D.C → ∀ p, Group r i p →
      ∃ C, HeightRows.Negligible r.b (fun v => ¬PreUnitLift.Tagged r.b (unitAt r D i) p m C v)

theorem fast_alternative (tests : WideWitness.jobs.all WideWitness.test = true)
    (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b)
    (peaks : PeakBatch.Peaks r D) (speeds : Speeds r D)
    (hi : i < r.groups) (fail : ¬ Pass r D i) :
    LastList r i (fastAt r D i) ∨ ∃ L U N P, FastRecords r D i (fastAt r D i) L U N P := by
  have hr := (List.of_mem_zip mem).1
  have first := (first_of_failure mem hb speeds (high_pass hr hb) hi fail).2
  obtain ⟨K,data⟩ := estimates mem hb peaks speeds hi
  have lo := data.low
  have left := data.band
  have gap := data.gap
  rcases PreMiss.firstLine tests mem hb (by omega : D.C ≤ (fastAt r D i:Int))
      data.span (by omega) (by omega) data.high data.peak first fail with early|rest
  · exact Or.inl early
  obtain ⟨U,N,P,all,fixed,one,diff,hit,tags⟩ := rest
  exact .inr ⟨K,U,N,P,all,fixed,one,diff,hit,tags⟩

structure LocalInputs (r : Obstruction.Row) (D : Requests.Data) : Prop where
  speed : NextPrice r D
  unit : SparseStarts r D
  reset : FiniteEnd r D

def LocalComparisons (b : Nat) :=
  ∀ r D, (r,D) ∈ Requests.records → r.b=b → LocalInputs r D

theorem LocalInputs.row (src : LocalInputs r D)
    (tests : WideWitness.jobs.all WideWitness.test = true)
    (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b)
    (peaks : PeakBatch.Peaks r D) (speeds : Speeds r D) : ComparisonRow r D := by
  refine ⟨⟨?_⟩,PreUnitLift.of_lines mem hb peaks speeds (fun i _ => cap_eq mem hb i)
    src.unit,src.reset⟩
  intro i hi fail first
  by_cases all : LastList r i (fastAt r D i)
  · exact Or.inl all
  obtain ⟨L,U,N,P,trained⟩ :=
    (fast_alternative tests mem hb peaks speeds hi fail).resolve_left all
  exact Or.inr (src.speed i hi fail first all L U N P trained)

theorem LocalComparisons.ready (src : LocalComparisons b) (hb : 128 ≤ b)
    (tests : WideWitness.jobs.all WideWitness.test = true)
    (peaks : ∀ r D, (r,D) ∈ Requests.records → r.b = b → PeakBatch.Peaks r D)
    (speeds : ∀ r D, (r,D) ∈ Requests.records → r.b = b → Speeds r D) : Comparisons b := by
  intro r D mem key
  exact (src r D mem key).row tests mem (by omega) (peaks _ _ mem key) (speeds _ _ mem key)

end Classification.General.Physical.Pre

import Classification.General.PreUnitLiftProtect
import Classification.General.PreUnitLiftSparse

/-!
The same onset constant works for all active groups and all allowable
boosts. Only a bounded set of exceptional starting values is added to
the failures of simultaneous prefixed success.
-/
namespace Classification.General.PreUnitLift
open Physical.Pre Matched HeightRows OrderedCharge.Batch GroupTiming

variable {r : Obstruction.Row} {D : Requests.Data} {i m C : Nat}

theorem space (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b)
    (hi : i < r.groups) (active : unitAt r D i+m < D.C) : m+2 ≤ r.b := by
  have cov := Requests.record_covered mem
  have low := Int.le_trans (min_le_floor cov hi) (unit_spec cov hi).1
  have := (room mem hb).2
  omega

theorem good_start (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b)
    (peaks : PeakBatch.Peaks r D) (prices : Speeds r D) (C : Nat) :
    ∃ V, ∀ v ≥ V, Prefixed r D C v → GoodStart r D (C+1) v := by
  have each (i : Fin r.groups) : ∃ V : Nat, ∀ v ≥ V, Prefixed r D C v →
      ∀ m n d : Nat, unitAt r D i.val+m < D.C → m < d → d ≤ r.b →
        (C+1)*(v+1) ≤ r.b^n → ∀ f : Nat → Int, f 0=v →
        Launch.Admissible r.b (unitAt r D i.val+m) (Group r i.val) 0 (f 0) →
        PreUnitRecord.Run r.b (unitAt r D i.val+m) 0 (d*r.b^n) f →
        (↑((d-m-1)*r.b^n : Nat):Int) ≤ f (d*r.b^n) := by
    obtain ⟨L,U,N,all⟩ := PreUnitRecord.stages mem hb peaks prices i.isLt
    obtain ⟨V,test⟩ := passage all (Nat.succ_pos C)
    refine ⟨V,?_⟩
    intro v hv covered m n d active pos top start f init ad steps
    rw [init] at ad
    exact test v hv (space mem hb i.isLt active) ad
      (fun j large => covered i.val i.isLt m active ad j (threshold (Nat.le_succ _) large))
      n d pos top start f init steps
  obtain ⟨V,bound⟩ := fin_bound (fun i => Classical.choose (each i))
  refine ⟨V,?_⟩
  intro v hv covered i hi m n d active pos top start f init ad steps
  have high := Classical.choose_spec (each ⟨i,hi⟩) v (Nat.le_trans (bound _) hv)
    covered m n d active pos top start f init ad (fun j _ => steps j)
  omega

theorem typical (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b)
    (peaks : PeakBatch.Peaks r D) (prices : Speeds r D)
    (good : ∃ C, Negligible r.b fun v => ¬ Prefixed r D C v) : Typical r D := by
  obtain ⟨C,small⟩ := good
  obtain ⟨V,start⟩ := good_start mem hb peaks prices C
  refine ⟨C+1,subset (union (bounded r.b V) small) ?_⟩
  intro v fail
  by_cases short : v < V
  · exact Or.inl short
  exact Or.inr (fun ready => fail (start v (by omega) ready))

theorem ready_union (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b)
    (each : ∀ i < r.groups, ∀ m : Nat, unitAt r D i+m < D.C →
      ∃ C, Negligible r.b fun v => ¬ Ready r D i m C v) :
    ∃ C, Negligible r.b fun v => ¬ Prefixed r D C v := by
  let P (i m C v : Nat) := unitAt r D i+m < D.C → Ready r D i m C v
  have mono (i m : Nat) {c d v : Nat} (le : c ≤ d) (good : P i m c v) : P i m d v :=
    fun active ad n size => good active ad n (threshold le size)
  have whole (i : Nat) (hi : i < r.groups) :
      ∃ C, Negligible r.b fun v => ¬ ∀ m < r.b, P i m C v := by
    apply gather r.b (P i) (mono i)
    intro m _
    by_cases active : unitAt r D i+m < D.C
    · obtain ⟨C,small⟩ := each i hi m active
      exact ⟨C,subset small (fun v bad ready => bad (fun _ => ready))⟩
    exact ⟨0,subset (bounded r.b 0) (fun v bad =>
      False.elim (bad (fun act => False.elim (active act))))⟩
  obtain ⟨C,small⟩ := gather r.groups (fun i c v => ∀ m < r.b, P i m c v)
    (fun i _ _ _ le all m hm => mono i m le (all m hm)) whole
  refine ⟨C,subset small ?_⟩
  intro v bad all
  apply bad
  intro i hi m act
  have := space mem hb hi act
  exact all i hi m (by omega) act

end Classification.General.PreUnitLift

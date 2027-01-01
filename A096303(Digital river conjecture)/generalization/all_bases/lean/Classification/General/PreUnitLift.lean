import Classification.General.PreUnitLiftTypical
import Classification.General.PreUnitLiftSuccess

/-! The remaining hypothesis of the prefix argument is a local
statement for one fixed unit price, boost and phase. It need only
be shown on groups with a realized unit line strictly below C. -/
namespace Classification.General.PreUnitLift

open Physical.Pre Matched HeightRows OrderedCharge.Batch LinePortion

def Tagged (b : Nat) (a p : Int) (m C v : Nat) :=
  Chart.Normal b (a+m) ⟨0,v⟩ p →
    ∀ n, C*(v+1) ≤ b^n → Success b a (m*b^n+v)

variable {r : Obstruction.Row} {D : Requests.Data} {i m : Nat}

theorem ready (hr : r ∈ Obstruction.rows)
    (tags : ∀ p, Group r i p →
      ∃ C, Negligible r.b fun v => ¬ Tagged r.b (unitAt r D i) p m C v) :
    ∃ C, Negligible r.b fun v => ¬ Ready r D i m C v := by
  let P (j C v : Nat) := j%r.groups=i →
    Tagged r.b (unitAt r D i) ↑(2^j*r.x : Nat) m C v
  have each (j : Nat) (_ : j < r.ell) : ∃ C, Negligible r.b fun v => ¬ P j C v := by
    by_cases same : j%r.groups=i
    · obtain ⟨C,thin⟩ := tags ↑(2^j*r.x : Nat) ⟨j,same,rfl⟩
      exact ⟨C,subset thin (fun _ bad good => bad (fun _ => good))⟩
    exact ⟨0,subset (bounded r.b 0)
      (fun _ bad => False.elim (bad (fun eq => False.elim (same eq))))⟩
  obtain ⟨C,thin⟩ := gather r.ell P
    (fun _ _ _ _ le good eq norm n size => good eq norm n (threshold le size)) each
  refine ⟨C,subset thin ?_⟩
  intro v bad whole
  apply bad
  rintro ⟨_,⟨j,idx,rfl⟩,phase⟩
  have ordinal := (Obstruction.row_period hr).pos
  have same : j%r.ell%r.groups=i := by rw [Nat.mod_mod_of_dvd _ (Obstruction.row_groups hr).2.1,idx]
  apply whole (j%r.ell) (Nat.mod_lt _ ordinal) same
  have label := PreTag.label_eq (m:=j%r.ell) (n:=j) hr (Nat.mod_mod _ _)
  simp only [PreTag.label,Int.ofNat_emod] at label
  simp only [Chart.Normal,Int.pow_zero,Int.one_mul] at phase ⊢
  exact phase.trans label.symm

def Local (r : Obstruction.Row) (D : Requests.Data) :=
  ∀ i < r.groups, ∀ m : Nat, unitAt r D i+m < D.C → ∀ p, Group r i p →
    ∃ C, Negligible r.b fun v => ¬ Tagged r.b (unitAt r D i) p m C v

theorem of_local (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b)
    (peaks : PeakBatch.Peaks r D) (prices : Speeds r D) (localData : Local r D) :
    Typical r D :=
  typical mem hb peaks prices (ready_union mem hb
    (fun i hi m active => ready (List.of_mem_zip mem).1 (localData i hi m active)))

/-- If the cap is C, every active price lies strictly below the cap.
The local hypothesis can then use the actual unit line. -/
theorem of_lines (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b)
    (peaks : PeakBatch.Peaks r D) (prices : Speeds r D)
    (cap : ∀ i < r.groups, SiteTiming.cap D i=D.C)
    (localData : ∀ i < r.groups, Realizes r.b (unitAt r D i) 0 (Group r i) →
      ∀ m : Nat, unitAt r D i+m < D.C → ∀ p, Group r i p →
      ∃ C, Negligible r.b fun v => ¬ Tagged r.b (unitAt r D i) p m C v) :
    Typical r D := by
  apply of_local mem hb peaks prices
  intro i hi m active
  have line := (unit_spec (Requests.record_covered mem) hi).2.2.2
  rw [cap i hi] at line
  exact localData i hi (line.resolve_left (by omega)) m active

end Classification.General.PreUnitLift

import Classification.General.WideWitnessGlobal
import Classification.General.WideWitnessInputs
import Classification.General.RequestsData

/-! Align every broad timing row with its two-digit witness.
Validity of the local propagation is conditional only on the
separately evaluated numerical comparisons. -/
namespace Classification.General.WideWitness

abbrev Record := Obstruction.Row × Requests.Data

def broad := Requests.records.filter (fun u => decide (128 ≤ u.1.b))

def fits (u : Record) (J : Job) :=
  decide (J.b=u.1.b ∧ J.x=u.1.x ∧ J.ell=u.1.ell ∧ J.A=u.2.C ∧
    J.A ≤ (J.b:Int) ∧ J.offsets.length = J.ell)

def aligned :=
  decide (broad.length = jobs.length) && (broad.zip jobs).all (fun p => fits p.1 p.2)

set_option maxRecDepth 7000 in
theorem checked_layout : aligned = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem counts :
    jobs.length = 742 ∧ (jobs.map Job.ell).sum = 16382 ∧
    (jobs.map (fun J => J.ell*B J.b)).sum = 674664896 := by
  decide +kernel

variable {r : Obstruction.Row} {D : Requests.Data}

theorem find (mem : (r,D) ∈ Requests.records) (base : 128 ≤ r.b) :
    ∃ J ∈ jobs, fits (r,D) J = true := by
  obtain ⟨size,all⟩ := Bool.and_eq_true_iff.mp checked_layout
  have listed : (r,D) ∈ broad := List.mem_filter.mpr ⟨mem,decide_eq_true base⟩
  have vert : (r,D) ∈ (broad.zip jobs).map Prod.fst :=
    (List.map_fst_zip (Nat.le_of_eq (of_decide_eq_true size))).symm ▸ listed
  obtain ⟨⟨row,J⟩,entry,eq⟩ := List.mem_map.mp vert
  change row = (r,D) at eq
  subst row
  exact ⟨J,(List.of_mem_zip entry).2,List.all_eq_true.mp all _ entry⟩

theorem good (tests : jobs.all test = true) (hr : r ∈ Obstruction.rows)
    (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b)
    (p : Int) (ok : Physical.AllPhases r p) :
    ∃ U : Nat → Int, WideTrack.Good r.b D.C p U := by
  obtain ⟨J,key,fit⟩ := find mem hb
  obtain ⟨base,rep,ell,cost,top,_⟩ := of_decide_eq_true fit
  dsimp only at base rep ell cost
  have period := Obstruction.row_period hr
  have localOK : GoodJob J := by
    refine ⟨by omega,top,by rw [ell]; exact period.pos,?_,List.all_eq_true.mp tests _ key⟩
    rw [base,rep,ell]
    exact period.hit
  obtain ⟨i,_,rfl⟩ := ok
  have all := localOK.track_good i
  rw [base,cost,rep] at all
  exact ⟨_,all⟩

end Classification.General.WideWitness

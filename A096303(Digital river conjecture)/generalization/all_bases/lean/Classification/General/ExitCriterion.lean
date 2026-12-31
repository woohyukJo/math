import Classification.General.ExitRequests

/-! Each signed request now ends at the start of the final cell.
The entry clock bound for the common coefficient must be shared by
the groups. Their initial height bounds and orders need not agree. -/
namespace Classification.General.ExitEval

open Launch Matched Physical Physical.Post FiniteEntrance GroupTiming

variable {b g I M M' N h : Nat} {A : Int} {allow : Int → Prop}
  {r : Obstruction.Row} {D : Requests.Data}

theorem raise_height (le : M ≤ M') (early : EarlyAt b I M A allow h) :
    EarlyAt b I M' A allow h := by
  intro t x live pos high norm below step
  obtain ⟨low,bad⟩ := early t x live pos (by omega) norm below step
  exact ⟨by omega,bad⟩

theorem bound_groups (data : ∀ i < g, ByClock r.b A (Group r i) I) :
    ∃ M N, ∀ i < g, ∀ h ≥ N, EarlyAt r.b I M A (Group r i) h := by
  induction g with
  | zero => exact ⟨0,0,by intros; omega⟩
  | succ k ih =>
    obtain ⟨M,N,prev⟩ := ih (fun i lt => data i (by omega))
    obtain ⟨K,T,here⟩ := data k (Nat.lt_succ_self _)
    refine ⟨max M K,max N T,?_⟩
    intro i li h hh
    by_cases last : i=k
    · subst i
      exact raise_height (Nat.le_max_right _ _) (here h (by omega))
    exact raise_height (Nat.le_max_left _ _) (prev i (by omega) h (by omega))

theorem all_phases (hr : r ∈ Obstruction.rows) (time : 2 ≤ I)
    (data : ∀ i < r.groups, ByClock r.b A (Group r i) I) :
    Launch.Early r.b A (AllPhases r) := by
  obtain ⟨M,N,all⟩ := bound_groups data
  refine ⟨I,M,N,time,?_⟩
  rintro h hh t x live pos high ⟨p,⟨k,_,tag⟩,norm⟩ below step
  have member : Group r (k%r.groups) p := ⟨k,rfl,tag⟩
  exact all _ (Nat.mod_lt k (Obstruction.row_groups hr).1) h hh t x live pos high
    ⟨p,member,norm⟩ below step

structure Inputs (r : Obstruction.Row) (D : Requests.Data) : Prop where
  shared : ∃ I, 2 ≤ I ∧ ∀ g < r.groups, (common r D g).Input I
  lower : ∀ i < r.groups, extra r D i = true → ∃ I, 2 ≤ I ∧ (special r D i).Input I

theorem Inputs.starts (source : Inputs r D) (mem : (r,D) ∈ rows)
    (keys : allCovered = true) (tests : roster.all test = true) : Starts r D := by
  obtain ⟨I,time,commonPrice⟩ := source.shared
  have hr := row mem
  refine ⟨all_phases hr time ?_,?_⟩
  · intro g hg
    exact (commonPrice g hg).by_clock hr (List.mem_append_left _ (common_mem mem hg)) keys tests
  intro i hi use width ne
  have needed : extra r D i = true := by simp [extra,use,width,ne]
  obtain ⟨I',time',low⟩ := source.lower i hi needed
  exact ByClock.early time' (low.by_clock hr
    (List.mem_append_right _ (special_mem mem hi use width ne)) keys tests)

end Classification.General.ExitEval

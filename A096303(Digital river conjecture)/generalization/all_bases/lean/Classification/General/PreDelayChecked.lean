import Classification.General.PreDelayInputs

/-! Split the finite checks into a separate kernel reduction for
each radix. No native arithmetic is used. -/
namespace Classification.General.PreDelay

theorem counts : jobs.length = 129 ∧ (jobs.map (fun J => J.cuts.length)).sum = 11752 := by
  decide +kernel

theorem roster : jobs.map Job.b = (List.range 129).map (128+·) := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem ok0 : part0.all test = true := by
  simp only [part0,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem ok1 : part1.all test = true := by
  simp only [part1,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem ok2 : part2.all test = true := by
  simp only [part2,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem ok3 : part3.all test = true := by
  simp only [part3,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem ok4 : part4.all test = true := by
  simp only [part4,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem ok5 : part5.all test = true := by
  simp only [part5,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem ok6 : part6.all test = true := by
  simp only [part6,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem ok7 : part7.all test = true := by
  simp only [part7,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem ok8 : part8.all test = true := by
  simp only [part8,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem ok9 : part9.all test = true := by
  simp only [part9,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem ok10 : part10.all test = true := by
  simp only [part10,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem ok11 : part11.all test = true := by
  simp only [part11,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem ok12 : part12.all test = true := by
  simp only [part12,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem ok13 : part13.all test = true := by
  simp only [part13,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem ok14 : part14.all test = true := by
  simp only [part14,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem ok15 : part15.all test = true := by
  simp only [part15,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem ok16 : part16.all test = true := by
  simp only [part16,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact by decide +kernel

theorem verified : jobs.all test = true := by
  simp only [jobs,groups,List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,
    ok0,ok1,ok2,ok3,ok4,ok5,ok6,ok7,ok8,ok9,ok10,ok11,ok12,ok13,ok14,ok15,ok16,Bool.and_self]

end Classification.General.PreDelay

import Classification.Cubic.Data

namespace Classification.Octal.Cubic

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

theorem full_1_0 : (List.range' 2 1).all fullCheck=true := by decide +kernel

theorem full_1_1 : (List.range' 3 1).all fullCheck=true := by decide +kernel

theorem full_1 : (List.range' 2 2).all fullCheck=true := by
  rw [show List.range' 2 2=List.range' 2 1 ++ List.range' 3 1 by decide +kernel]
  simp only [List.all_append,full_1_0,full_1_1,Bool.and_self]

theorem full_3_0 : (List.range' 6 1).all fullCheck=true := by decide +kernel

theorem full_3_1 : (List.range' 7 1).all fullCheck=true := by decide +kernel

theorem full_3 : (List.range' 6 2).all fullCheck=true := by
  rw [show List.range' 6 2=List.range' 6 1 ++ List.range' 7 1 by decide +kernel]
  simp only [List.all_append,full_3_0,full_3_1,Bool.and_self]

theorem full_5_0 : (List.range' 10 1).all fullCheck=true := by decide +kernel

theorem full_5_1 : (List.range' 11 1).all fullCheck=true := by decide +kernel

theorem full_5 : (List.range' 10 2).all fullCheck=true := by
  rw [show List.range' 10 2=List.range' 10 1 ++ List.range' 11 1 by decide +kernel]
  simp only [List.all_append,full_5_0,full_5_1,Bool.and_self]

theorem full_7_0 : (List.range' 14 1).all fullCheck=true := by decide +kernel

theorem full_7_1 : (List.range' 15 1).all fullCheck=true := by decide +kernel

theorem full_7 : (List.range' 14 2).all fullCheck=true := by
  rw [show List.range' 14 2=List.range' 14 1 ++ List.range' 15 1 by decide +kernel]
  simp only [List.all_append,full_7_0,full_7_1,Bool.and_self]

theorem full_9_0 : (List.range' 18 1).all fullCheck=true := by decide +kernel

theorem full_9_1 : (List.range' 19 1).all fullCheck=true := by decide +kernel

theorem full_9 : (List.range' 18 2).all fullCheck=true := by
  rw [show List.range' 18 2=List.range' 18 1 ++ List.range' 19 1 by decide +kernel]
  simp only [List.all_append,full_9_0,full_9_1,Bool.and_self]

theorem full_11_0 : (List.range' 22 1).all fullCheck=true := by decide +kernel

theorem full_11_1 : (List.range' 23 1).all fullCheck=true := by decide +kernel

theorem full_11 : (List.range' 22 2).all fullCheck=true := by
  rw [show List.range' 22 2=List.range' 22 1 ++ List.range' 23 1 by decide +kernel]
  simp only [List.all_append,full_11_0,full_11_1,Bool.and_self]

theorem full_13_0 : (List.range' 26 1).all fullCheck=true := by decide +kernel

theorem full_13_1 : (List.range' 27 1).all fullCheck=true := by decide +kernel

theorem full_13 : (List.range' 26 2).all fullCheck=true := by
  rw [show List.range' 26 2=List.range' 26 1 ++ List.range' 27 1 by decide +kernel]
  simp only [List.all_append,full_13_0,full_13_1,Bool.and_self]

theorem full_15_0 : (List.range' 30 1).all fullCheck=true := by decide +kernel

theorem full_15_1 : (List.range' 31 1).all fullCheck=true := by decide +kernel

theorem full_15 : (List.range' 30 2).all fullCheck=true := by
  rw [show List.range' 30 2=List.range' 30 1 ++ List.range' 31 1 by decide +kernel]
  simp only [List.all_append,full_15_0,full_15_1,Bool.and_self]

end Classification.Octal.Cubic

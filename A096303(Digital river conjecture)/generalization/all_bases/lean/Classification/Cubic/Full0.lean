import Classification.Cubic.Data

namespace Classification.Octal.Cubic

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

theorem full_0_0 : (List.range' 0 1).all fullCheck=true := by decide +kernel

theorem full_0_1 : (List.range' 1 1).all fullCheck=true := by decide +kernel

theorem full_0 : (List.range' 0 2).all fullCheck=true := by
  rw [show List.range' 0 2=List.range' 0 1 ++ List.range' 1 1 by decide +kernel]
  simp only [List.all_append,full_0_0,full_0_1,Bool.and_self]

theorem full_2_0 : (List.range' 4 1).all fullCheck=true := by decide +kernel

theorem full_2_1 : (List.range' 5 1).all fullCheck=true := by decide +kernel

theorem full_2 : (List.range' 4 2).all fullCheck=true := by
  rw [show List.range' 4 2=List.range' 4 1 ++ List.range' 5 1 by decide +kernel]
  simp only [List.all_append,full_2_0,full_2_1,Bool.and_self]

theorem full_4_0 : (List.range' 8 1).all fullCheck=true := by decide +kernel

theorem full_4_1 : (List.range' 9 1).all fullCheck=true := by decide +kernel

theorem full_4 : (List.range' 8 2).all fullCheck=true := by
  rw [show List.range' 8 2=List.range' 8 1 ++ List.range' 9 1 by decide +kernel]
  simp only [List.all_append,full_4_0,full_4_1,Bool.and_self]

theorem full_6_0 : (List.range' 12 1).all fullCheck=true := by decide +kernel

theorem full_6_1 : (List.range' 13 1).all fullCheck=true := by decide +kernel

theorem full_6 : (List.range' 12 2).all fullCheck=true := by
  rw [show List.range' 12 2=List.range' 12 1 ++ List.range' 13 1 by decide +kernel]
  simp only [List.all_append,full_6_0,full_6_1,Bool.and_self]

theorem full_8_0 : (List.range' 16 1).all fullCheck=true := by decide +kernel

theorem full_8_1 : (List.range' 17 1).all fullCheck=true := by decide +kernel

theorem full_8 : (List.range' 16 2).all fullCheck=true := by
  rw [show List.range' 16 2=List.range' 16 1 ++ List.range' 17 1 by decide +kernel]
  simp only [List.all_append,full_8_0,full_8_1,Bool.and_self]

theorem full_10_0 : (List.range' 20 1).all fullCheck=true := by decide +kernel

theorem full_10_1 : (List.range' 21 1).all fullCheck=true := by decide +kernel

theorem full_10 : (List.range' 20 2).all fullCheck=true := by
  rw [show List.range' 20 2=List.range' 20 1 ++ List.range' 21 1 by decide +kernel]
  simp only [List.all_append,full_10_0,full_10_1,Bool.and_self]

theorem full_12_0 : (List.range' 24 1).all fullCheck=true := by decide +kernel

theorem full_12_1 : (List.range' 25 1).all fullCheck=true := by decide +kernel

theorem full_12 : (List.range' 24 2).all fullCheck=true := by
  rw [show List.range' 24 2=List.range' 24 1 ++ List.range' 25 1 by decide +kernel]
  simp only [List.all_append,full_12_0,full_12_1,Bool.and_self]

theorem full_14_0 : (List.range' 28 1).all fullCheck=true := by decide +kernel

theorem full_14_1 : (List.range' 29 1).all fullCheck=true := by decide +kernel

theorem full_14 : (List.range' 28 2).all fullCheck=true := by
  rw [show List.range' 28 2=List.range' 28 1 ++ List.range' 29 1 by decide +kernel]
  simp only [List.all_append,full_14_0,full_14_1,Bool.and_self]

end Classification.Octal.Cubic

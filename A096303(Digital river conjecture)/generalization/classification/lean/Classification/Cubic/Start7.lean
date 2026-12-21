import Classification.Cubic.Data

namespace Classification.Octal.Cubic

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

theorem start_7_0 : (List.range' 56 2).all startCheck=true := by decide +kernel

theorem start_7_2 : (List.range' 58 2).all startCheck=true := by decide +kernel

theorem start_7_4 : (List.range' 60 2).all startCheck=true := by decide +kernel

theorem start_7_6 : (List.range' 62 2).all startCheck=true := by decide +kernel

theorem start_7 : (List.range' 56 8).all startCheck=true := by
  rw [show List.range' 56 8=List.range' 56 2 ++ List.range' 58 2 ++ List.range' 60 2 ++ List.range' 62 2 by decide +kernel]
  simp only [List.all_append,start_7_0,start_7_2,start_7_4,start_7_6,Bool.and_self]

theorem start_15_0 : (List.range' 120 2).all startCheck=true := by decide +kernel

theorem start_15_2 : (List.range' 122 2).all startCheck=true := by decide +kernel

theorem start_15_4 : (List.range' 124 2).all startCheck=true := by decide +kernel

theorem start_15_6 : (List.range' 126 2).all startCheck=true := by decide +kernel

theorem start_15 : (List.range' 120 8).all startCheck=true := by
  rw [show List.range' 120 8=List.range' 120 2 ++ List.range' 122 2 ++ List.range' 124 2 ++ List.range' 126 2 by decide +kernel]
  simp only [List.all_append,start_15_0,start_15_2,start_15_4,start_15_6,Bool.and_self]

theorem start_23_0 : (List.range' 184 2).all startCheck=true := by decide +kernel

theorem start_23_2 : (List.range' 186 2).all startCheck=true := by decide +kernel

theorem start_23_4 : (List.range' 188 2).all startCheck=true := by decide +kernel

theorem start_23_6 : (List.range' 190 2).all startCheck=true := by decide +kernel

theorem start_23 : (List.range' 184 8).all startCheck=true := by
  rw [show List.range' 184 8=List.range' 184 2 ++ List.range' 186 2 ++ List.range' 188 2 ++ List.range' 190 2 by decide +kernel]
  simp only [List.all_append,start_23_0,start_23_2,start_23_4,start_23_6,Bool.and_self]

theorem start_31_0 : (List.range' 248 2).all startCheck=true := by decide +kernel

theorem start_31_2 : (List.range' 250 2).all startCheck=true := by decide +kernel

theorem start_31_4 : (List.range' 252 2).all startCheck=true := by decide +kernel

theorem start_31_6 : (List.range' 254 2).all startCheck=true := by decide +kernel

theorem start_31 : (List.range' 248 8).all startCheck=true := by
  rw [show List.range' 248 8=List.range' 248 2 ++ List.range' 250 2 ++ List.range' 252 2 ++ List.range' 254 2 by decide +kernel]
  simp only [List.all_append,start_31_0,start_31_2,start_31_4,start_31_6,Bool.and_self]

theorem start_39_0 : (List.range' 312 2).all startCheck=true := by decide +kernel

theorem start_39_2 : (List.range' 314 2).all startCheck=true := by decide +kernel

theorem start_39_4 : (List.range' 316 2).all startCheck=true := by decide +kernel

theorem start_39_6 : (List.range' 318 2).all startCheck=true := by decide +kernel

theorem start_39 : (List.range' 312 8).all startCheck=true := by
  rw [show List.range' 312 8=List.range' 312 2 ++ List.range' 314 2 ++ List.range' 316 2 ++ List.range' 318 2 by decide +kernel]
  simp only [List.all_append,start_39_0,start_39_2,start_39_4,start_39_6,Bool.and_self]

theorem start_47_0 : (List.range' 376 2).all startCheck=true := by decide +kernel

theorem start_47_2 : (List.range' 378 2).all startCheck=true := by decide +kernel

theorem start_47_4 : (List.range' 380 2).all startCheck=true := by decide +kernel

theorem start_47_6 : (List.range' 382 2).all startCheck=true := by decide +kernel

theorem start_47 : (List.range' 376 8).all startCheck=true := by
  rw [show List.range' 376 8=List.range' 376 2 ++ List.range' 378 2 ++ List.range' 380 2 ++ List.range' 382 2 by decide +kernel]
  simp only [List.all_append,start_47_0,start_47_2,start_47_4,start_47_6,Bool.and_self]

theorem start_55_0 : (List.range' 440 2).all startCheck=true := by decide +kernel

theorem start_55_2 : (List.range' 442 2).all startCheck=true := by decide +kernel

theorem start_55_4 : (List.range' 444 2).all startCheck=true := by decide +kernel

theorem start_55_6 : (List.range' 446 2).all startCheck=true := by decide +kernel

theorem start_55 : (List.range' 440 8).all startCheck=true := by
  rw [show List.range' 440 8=List.range' 440 2 ++ List.range' 442 2 ++ List.range' 444 2 ++ List.range' 446 2 by decide +kernel]
  simp only [List.all_append,start_55_0,start_55_2,start_55_4,start_55_6,Bool.and_self]

theorem start_63_0 : (List.range' 504 2).all startCheck=true := by decide +kernel

theorem start_63_2 : (List.range' 506 2).all startCheck=true := by decide +kernel

theorem start_63_4 : (List.range' 508 2).all startCheck=true := by decide +kernel

theorem start_63_6 : (List.range' 510 2).all startCheck=true := by decide +kernel

theorem start_63 : (List.range' 504 8).all startCheck=true := by
  rw [show List.range' 504 8=List.range' 504 2 ++ List.range' 506 2 ++ List.range' 508 2 ++ List.range' 510 2 by decide +kernel]
  simp only [List.all_append,start_63_0,start_63_2,start_63_4,start_63_6,Bool.and_self]

end Classification.Octal.Cubic

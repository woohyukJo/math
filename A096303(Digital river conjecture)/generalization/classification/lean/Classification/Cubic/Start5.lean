import Classification.Cubic.Data

namespace Classification.Octal.Cubic

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

theorem start_5_0 : (List.range' 40 2).all startCheck=true := by decide +kernel

theorem start_5_2 : (List.range' 42 2).all startCheck=true := by decide +kernel

theorem start_5_4 : (List.range' 44 2).all startCheck=true := by decide +kernel

theorem start_5_6 : (List.range' 46 2).all startCheck=true := by decide +kernel

theorem start_5 : (List.range' 40 8).all startCheck=true := by
  rw [show List.range' 40 8=List.range' 40 2 ++ List.range' 42 2 ++ List.range' 44 2 ++ List.range' 46 2 by decide +kernel]
  simp only [List.all_append,start_5_0,start_5_2,start_5_4,start_5_6,Bool.and_self]

theorem start_13_0 : (List.range' 104 2).all startCheck=true := by decide +kernel

theorem start_13_2 : (List.range' 106 2).all startCheck=true := by decide +kernel

theorem start_13_4 : (List.range' 108 2).all startCheck=true := by decide +kernel

theorem start_13_6 : (List.range' 110 2).all startCheck=true := by decide +kernel

theorem start_13 : (List.range' 104 8).all startCheck=true := by
  rw [show List.range' 104 8=List.range' 104 2 ++ List.range' 106 2 ++ List.range' 108 2 ++ List.range' 110 2 by decide +kernel]
  simp only [List.all_append,start_13_0,start_13_2,start_13_4,start_13_6,Bool.and_self]

theorem start_21_0 : (List.range' 168 2).all startCheck=true := by decide +kernel

theorem start_21_2 : (List.range' 170 2).all startCheck=true := by decide +kernel

theorem start_21_4 : (List.range' 172 2).all startCheck=true := by decide +kernel

theorem start_21_6 : (List.range' 174 2).all startCheck=true := by decide +kernel

theorem start_21 : (List.range' 168 8).all startCheck=true := by
  rw [show List.range' 168 8=List.range' 168 2 ++ List.range' 170 2 ++ List.range' 172 2 ++ List.range' 174 2 by decide +kernel]
  simp only [List.all_append,start_21_0,start_21_2,start_21_4,start_21_6,Bool.and_self]

theorem start_29_0 : (List.range' 232 2).all startCheck=true := by decide +kernel

theorem start_29_2 : (List.range' 234 2).all startCheck=true := by decide +kernel

theorem start_29_4 : (List.range' 236 2).all startCheck=true := by decide +kernel

theorem start_29_6 : (List.range' 238 2).all startCheck=true := by decide +kernel

theorem start_29 : (List.range' 232 8).all startCheck=true := by
  rw [show List.range' 232 8=List.range' 232 2 ++ List.range' 234 2 ++ List.range' 236 2 ++ List.range' 238 2 by decide +kernel]
  simp only [List.all_append,start_29_0,start_29_2,start_29_4,start_29_6,Bool.and_self]

theorem start_37_0 : (List.range' 296 2).all startCheck=true := by decide +kernel

theorem start_37_2 : (List.range' 298 2).all startCheck=true := by decide +kernel

theorem start_37_4 : (List.range' 300 2).all startCheck=true := by decide +kernel

theorem start_37_6 : (List.range' 302 2).all startCheck=true := by decide +kernel

theorem start_37 : (List.range' 296 8).all startCheck=true := by
  rw [show List.range' 296 8=List.range' 296 2 ++ List.range' 298 2 ++ List.range' 300 2 ++ List.range' 302 2 by decide +kernel]
  simp only [List.all_append,start_37_0,start_37_2,start_37_4,start_37_6,Bool.and_self]

theorem start_45_0 : (List.range' 360 2).all startCheck=true := by decide +kernel

theorem start_45_2 : (List.range' 362 2).all startCheck=true := by decide +kernel

theorem start_45_4 : (List.range' 364 2).all startCheck=true := by decide +kernel

theorem start_45_6 : (List.range' 366 2).all startCheck=true := by decide +kernel

theorem start_45 : (List.range' 360 8).all startCheck=true := by
  rw [show List.range' 360 8=List.range' 360 2 ++ List.range' 362 2 ++ List.range' 364 2 ++ List.range' 366 2 by decide +kernel]
  simp only [List.all_append,start_45_0,start_45_2,start_45_4,start_45_6,Bool.and_self]

theorem start_53_0 : (List.range' 424 2).all startCheck=true := by decide +kernel

theorem start_53_2 : (List.range' 426 2).all startCheck=true := by decide +kernel

theorem start_53_4 : (List.range' 428 2).all startCheck=true := by decide +kernel

theorem start_53_6 : (List.range' 430 2).all startCheck=true := by decide +kernel

theorem start_53 : (List.range' 424 8).all startCheck=true := by
  rw [show List.range' 424 8=List.range' 424 2 ++ List.range' 426 2 ++ List.range' 428 2 ++ List.range' 430 2 by decide +kernel]
  simp only [List.all_append,start_53_0,start_53_2,start_53_4,start_53_6,Bool.and_self]

theorem start_61_0 : (List.range' 488 2).all startCheck=true := by decide +kernel

theorem start_61_2 : (List.range' 490 2).all startCheck=true := by decide +kernel

theorem start_61_4 : (List.range' 492 2).all startCheck=true := by decide +kernel

theorem start_61_6 : (List.range' 494 2).all startCheck=true := by decide +kernel

theorem start_61 : (List.range' 488 8).all startCheck=true := by
  rw [show List.range' 488 8=List.range' 488 2 ++ List.range' 490 2 ++ List.range' 492 2 ++ List.range' 494 2 by decide +kernel]
  simp only [List.all_append,start_61_0,start_61_2,start_61_4,start_61_6,Bool.and_self]

end Classification.Octal.Cubic

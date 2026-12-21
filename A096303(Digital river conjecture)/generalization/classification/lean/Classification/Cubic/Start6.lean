import Classification.Cubic.Data

namespace Classification.Octal.Cubic

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

theorem start_6_0 : (List.range' 48 2).all startCheck=true := by decide +kernel

theorem start_6_2 : (List.range' 50 2).all startCheck=true := by decide +kernel

theorem start_6_4 : (List.range' 52 2).all startCheck=true := by decide +kernel

theorem start_6_6 : (List.range' 54 2).all startCheck=true := by decide +kernel

theorem start_6 : (List.range' 48 8).all startCheck=true := by
  rw [show List.range' 48 8=List.range' 48 2 ++ List.range' 50 2 ++ List.range' 52 2 ++ List.range' 54 2 by decide +kernel]
  simp only [List.all_append,start_6_0,start_6_2,start_6_4,start_6_6,Bool.and_self]

theorem start_14_0 : (List.range' 112 2).all startCheck=true := by decide +kernel

theorem start_14_2 : (List.range' 114 2).all startCheck=true := by decide +kernel

theorem start_14_4 : (List.range' 116 2).all startCheck=true := by decide +kernel

theorem start_14_6 : (List.range' 118 2).all startCheck=true := by decide +kernel

theorem start_14 : (List.range' 112 8).all startCheck=true := by
  rw [show List.range' 112 8=List.range' 112 2 ++ List.range' 114 2 ++ List.range' 116 2 ++ List.range' 118 2 by decide +kernel]
  simp only [List.all_append,start_14_0,start_14_2,start_14_4,start_14_6,Bool.and_self]

theorem start_22_0 : (List.range' 176 2).all startCheck=true := by decide +kernel

theorem start_22_2 : (List.range' 178 2).all startCheck=true := by decide +kernel

theorem start_22_4 : (List.range' 180 2).all startCheck=true := by decide +kernel

theorem start_22_6 : (List.range' 182 2).all startCheck=true := by decide +kernel

theorem start_22 : (List.range' 176 8).all startCheck=true := by
  rw [show List.range' 176 8=List.range' 176 2 ++ List.range' 178 2 ++ List.range' 180 2 ++ List.range' 182 2 by decide +kernel]
  simp only [List.all_append,start_22_0,start_22_2,start_22_4,start_22_6,Bool.and_self]

theorem start_30_0 : (List.range' 240 2).all startCheck=true := by decide +kernel

theorem start_30_2 : (List.range' 242 2).all startCheck=true := by decide +kernel

theorem start_30_4 : (List.range' 244 2).all startCheck=true := by decide +kernel

theorem start_30_6 : (List.range' 246 2).all startCheck=true := by decide +kernel

theorem start_30 : (List.range' 240 8).all startCheck=true := by
  rw [show List.range' 240 8=List.range' 240 2 ++ List.range' 242 2 ++ List.range' 244 2 ++ List.range' 246 2 by decide +kernel]
  simp only [List.all_append,start_30_0,start_30_2,start_30_4,start_30_6,Bool.and_self]

theorem start_38_0 : (List.range' 304 2).all startCheck=true := by decide +kernel

theorem start_38_2 : (List.range' 306 2).all startCheck=true := by decide +kernel

theorem start_38_4 : (List.range' 308 2).all startCheck=true := by decide +kernel

theorem start_38_6 : (List.range' 310 2).all startCheck=true := by decide +kernel

theorem start_38 : (List.range' 304 8).all startCheck=true := by
  rw [show List.range' 304 8=List.range' 304 2 ++ List.range' 306 2 ++ List.range' 308 2 ++ List.range' 310 2 by decide +kernel]
  simp only [List.all_append,start_38_0,start_38_2,start_38_4,start_38_6,Bool.and_self]

theorem start_46_0 : (List.range' 368 2).all startCheck=true := by decide +kernel

theorem start_46_2 : (List.range' 370 2).all startCheck=true := by decide +kernel

theorem start_46_4 : (List.range' 372 2).all startCheck=true := by decide +kernel

theorem start_46_6 : (List.range' 374 2).all startCheck=true := by decide +kernel

theorem start_46 : (List.range' 368 8).all startCheck=true := by
  rw [show List.range' 368 8=List.range' 368 2 ++ List.range' 370 2 ++ List.range' 372 2 ++ List.range' 374 2 by decide +kernel]
  simp only [List.all_append,start_46_0,start_46_2,start_46_4,start_46_6,Bool.and_self]

theorem start_54_0 : (List.range' 432 2).all startCheck=true := by decide +kernel

theorem start_54_2 : (List.range' 434 2).all startCheck=true := by decide +kernel

theorem start_54_4 : (List.range' 436 2).all startCheck=true := by decide +kernel

theorem start_54_6 : (List.range' 438 2).all startCheck=true := by decide +kernel

theorem start_54 : (List.range' 432 8).all startCheck=true := by
  rw [show List.range' 432 8=List.range' 432 2 ++ List.range' 434 2 ++ List.range' 436 2 ++ List.range' 438 2 by decide +kernel]
  simp only [List.all_append,start_54_0,start_54_2,start_54_4,start_54_6,Bool.and_self]

theorem start_62_0 : (List.range' 496 2).all startCheck=true := by decide +kernel

theorem start_62_2 : (List.range' 498 2).all startCheck=true := by decide +kernel

theorem start_62_4 : (List.range' 500 2).all startCheck=true := by decide +kernel

theorem start_62_6 : (List.range' 502 2).all startCheck=true := by decide +kernel

theorem start_62 : (List.range' 496 8).all startCheck=true := by
  rw [show List.range' 496 8=List.range' 496 2 ++ List.range' 498 2 ++ List.range' 500 2 ++ List.range' 502 2 by decide +kernel]
  simp only [List.all_append,start_62_0,start_62_2,start_62_4,start_62_6,Bool.and_self]

end Classification.Octal.Cubic

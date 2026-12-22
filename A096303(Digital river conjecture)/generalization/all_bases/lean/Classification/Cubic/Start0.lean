import Classification.Cubic.Data

namespace Classification.Octal.Cubic

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

theorem start_0_0 : (List.range' 0 2).all startCheck=true := by decide +kernel

theorem start_0_2 : (List.range' 2 2).all startCheck=true := by decide +kernel

theorem start_0_4 : (List.range' 4 2).all startCheck=true := by decide +kernel

theorem start_0_6 : (List.range' 6 2).all startCheck=true := by decide +kernel

theorem start_0 : (List.range' 0 8).all startCheck=true := by
  rw [show List.range' 0 8=List.range' 0 2 ++ List.range' 2 2 ++ List.range' 4 2 ++ List.range' 6 2 by decide +kernel]
  simp only [List.all_append,start_0_0,start_0_2,start_0_4,start_0_6,Bool.and_self]

theorem start_8_0 : (List.range' 64 2).all startCheck=true := by decide +kernel

theorem start_8_2 : (List.range' 66 2).all startCheck=true := by decide +kernel

theorem start_8_4 : (List.range' 68 2).all startCheck=true := by decide +kernel

theorem start_8_6 : (List.range' 70 2).all startCheck=true := by decide +kernel

theorem start_8 : (List.range' 64 8).all startCheck=true := by
  rw [show List.range' 64 8=List.range' 64 2 ++ List.range' 66 2 ++ List.range' 68 2 ++ List.range' 70 2 by decide +kernel]
  simp only [List.all_append,start_8_0,start_8_2,start_8_4,start_8_6,Bool.and_self]

theorem start_16_0 : (List.range' 128 2).all startCheck=true := by decide +kernel

theorem start_16_2 : (List.range' 130 2).all startCheck=true := by decide +kernel

theorem start_16_4 : (List.range' 132 2).all startCheck=true := by decide +kernel

theorem start_16_6 : (List.range' 134 2).all startCheck=true := by decide +kernel

theorem start_16 : (List.range' 128 8).all startCheck=true := by
  rw [show List.range' 128 8=List.range' 128 2 ++ List.range' 130 2 ++ List.range' 132 2 ++ List.range' 134 2 by decide +kernel]
  simp only [List.all_append,start_16_0,start_16_2,start_16_4,start_16_6,Bool.and_self]

theorem start_24_0 : (List.range' 192 2).all startCheck=true := by decide +kernel

theorem start_24_2 : (List.range' 194 2).all startCheck=true := by decide +kernel

theorem start_24_4 : (List.range' 196 2).all startCheck=true := by decide +kernel

theorem start_24_6 : (List.range' 198 2).all startCheck=true := by decide +kernel

theorem start_24 : (List.range' 192 8).all startCheck=true := by
  rw [show List.range' 192 8=List.range' 192 2 ++ List.range' 194 2 ++ List.range' 196 2 ++ List.range' 198 2 by decide +kernel]
  simp only [List.all_append,start_24_0,start_24_2,start_24_4,start_24_6,Bool.and_self]

theorem start_32_0 : (List.range' 256 2).all startCheck=true := by decide +kernel

theorem start_32_2 : (List.range' 258 2).all startCheck=true := by decide +kernel

theorem start_32_4 : (List.range' 260 2).all startCheck=true := by decide +kernel

theorem start_32_6 : (List.range' 262 2).all startCheck=true := by decide +kernel

theorem start_32 : (List.range' 256 8).all startCheck=true := by
  rw [show List.range' 256 8=List.range' 256 2 ++ List.range' 258 2 ++ List.range' 260 2 ++ List.range' 262 2 by decide +kernel]
  simp only [List.all_append,start_32_0,start_32_2,start_32_4,start_32_6,Bool.and_self]

theorem start_40_0 : (List.range' 320 2).all startCheck=true := by decide +kernel

theorem start_40_2 : (List.range' 322 2).all startCheck=true := by decide +kernel

theorem start_40_4 : (List.range' 324 2).all startCheck=true := by decide +kernel

theorem start_40_6 : (List.range' 326 2).all startCheck=true := by decide +kernel

theorem start_40 : (List.range' 320 8).all startCheck=true := by
  rw [show List.range' 320 8=List.range' 320 2 ++ List.range' 322 2 ++ List.range' 324 2 ++ List.range' 326 2 by decide +kernel]
  simp only [List.all_append,start_40_0,start_40_2,start_40_4,start_40_6,Bool.and_self]

theorem start_48_0 : (List.range' 384 2).all startCheck=true := by decide +kernel

theorem start_48_2 : (List.range' 386 2).all startCheck=true := by decide +kernel

theorem start_48_4 : (List.range' 388 2).all startCheck=true := by decide +kernel

theorem start_48_6 : (List.range' 390 2).all startCheck=true := by decide +kernel

theorem start_48 : (List.range' 384 8).all startCheck=true := by
  rw [show List.range' 384 8=List.range' 384 2 ++ List.range' 386 2 ++ List.range' 388 2 ++ List.range' 390 2 by decide +kernel]
  simp only [List.all_append,start_48_0,start_48_2,start_48_4,start_48_6,Bool.and_self]

theorem start_56_0 : (List.range' 448 2).all startCheck=true := by decide +kernel

theorem start_56_2 : (List.range' 450 2).all startCheck=true := by decide +kernel

theorem start_56_4 : (List.range' 452 2).all startCheck=true := by decide +kernel

theorem start_56_6 : (List.range' 454 2).all startCheck=true := by decide +kernel

theorem start_56 : (List.range' 448 8).all startCheck=true := by
  rw [show List.range' 448 8=List.range' 448 2 ++ List.range' 450 2 ++ List.range' 452 2 ++ List.range' 454 2 by decide +kernel]
  simp only [List.all_append,start_56_0,start_56_2,start_56_4,start_56_6,Bool.and_self]

end Classification.Octal.Cubic

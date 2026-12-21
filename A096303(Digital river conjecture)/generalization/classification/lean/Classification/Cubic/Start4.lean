import Classification.Cubic.Data

namespace Classification.Octal.Cubic

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

theorem start_4_0 : (List.range' 32 2).all startCheck=true := by decide +kernel

theorem start_4_2 : (List.range' 34 2).all startCheck=true := by decide +kernel

theorem start_4_4 : (List.range' 36 2).all startCheck=true := by decide +kernel

theorem start_4_6 : (List.range' 38 2).all startCheck=true := by decide +kernel

theorem start_4 : (List.range' 32 8).all startCheck=true := by
  rw [show List.range' 32 8=List.range' 32 2 ++ List.range' 34 2 ++ List.range' 36 2 ++ List.range' 38 2 by decide +kernel]
  simp only [List.all_append,start_4_0,start_4_2,start_4_4,start_4_6,Bool.and_self]

theorem start_12_0 : (List.range' 96 2).all startCheck=true := by decide +kernel

theorem start_12_2 : (List.range' 98 2).all startCheck=true := by decide +kernel

theorem start_12_4 : (List.range' 100 2).all startCheck=true := by decide +kernel

theorem start_12_6 : (List.range' 102 2).all startCheck=true := by decide +kernel

theorem start_12 : (List.range' 96 8).all startCheck=true := by
  rw [show List.range' 96 8=List.range' 96 2 ++ List.range' 98 2 ++ List.range' 100 2 ++ List.range' 102 2 by decide +kernel]
  simp only [List.all_append,start_12_0,start_12_2,start_12_4,start_12_6,Bool.and_self]

theorem start_20_0 : (List.range' 160 2).all startCheck=true := by decide +kernel

theorem start_20_2 : (List.range' 162 2).all startCheck=true := by decide +kernel

theorem start_20_4 : (List.range' 164 2).all startCheck=true := by decide +kernel

theorem start_20_6 : (List.range' 166 2).all startCheck=true := by decide +kernel

theorem start_20 : (List.range' 160 8).all startCheck=true := by
  rw [show List.range' 160 8=List.range' 160 2 ++ List.range' 162 2 ++ List.range' 164 2 ++ List.range' 166 2 by decide +kernel]
  simp only [List.all_append,start_20_0,start_20_2,start_20_4,start_20_6,Bool.and_self]

theorem start_28_0 : (List.range' 224 2).all startCheck=true := by decide +kernel

theorem start_28_2 : (List.range' 226 2).all startCheck=true := by decide +kernel

theorem start_28_4 : (List.range' 228 2).all startCheck=true := by decide +kernel

theorem start_28_6 : (List.range' 230 2).all startCheck=true := by decide +kernel

theorem start_28 : (List.range' 224 8).all startCheck=true := by
  rw [show List.range' 224 8=List.range' 224 2 ++ List.range' 226 2 ++ List.range' 228 2 ++ List.range' 230 2 by decide +kernel]
  simp only [List.all_append,start_28_0,start_28_2,start_28_4,start_28_6,Bool.and_self]

theorem start_36_0 : (List.range' 288 2).all startCheck=true := by decide +kernel

theorem start_36_2 : (List.range' 290 2).all startCheck=true := by decide +kernel

theorem start_36_4 : (List.range' 292 2).all startCheck=true := by decide +kernel

theorem start_36_6 : (List.range' 294 2).all startCheck=true := by decide +kernel

theorem start_36 : (List.range' 288 8).all startCheck=true := by
  rw [show List.range' 288 8=List.range' 288 2 ++ List.range' 290 2 ++ List.range' 292 2 ++ List.range' 294 2 by decide +kernel]
  simp only [List.all_append,start_36_0,start_36_2,start_36_4,start_36_6,Bool.and_self]

theorem start_44_0 : (List.range' 352 2).all startCheck=true := by decide +kernel

theorem start_44_2 : (List.range' 354 2).all startCheck=true := by decide +kernel

theorem start_44_4 : (List.range' 356 2).all startCheck=true := by decide +kernel

theorem start_44_6 : (List.range' 358 2).all startCheck=true := by decide +kernel

theorem start_44 : (List.range' 352 8).all startCheck=true := by
  rw [show List.range' 352 8=List.range' 352 2 ++ List.range' 354 2 ++ List.range' 356 2 ++ List.range' 358 2 by decide +kernel]
  simp only [List.all_append,start_44_0,start_44_2,start_44_4,start_44_6,Bool.and_self]

theorem start_52_0 : (List.range' 416 2).all startCheck=true := by decide +kernel

theorem start_52_2 : (List.range' 418 2).all startCheck=true := by decide +kernel

theorem start_52_4 : (List.range' 420 2).all startCheck=true := by decide +kernel

theorem start_52_6 : (List.range' 422 2).all startCheck=true := by decide +kernel

theorem start_52 : (List.range' 416 8).all startCheck=true := by
  rw [show List.range' 416 8=List.range' 416 2 ++ List.range' 418 2 ++ List.range' 420 2 ++ List.range' 422 2 by decide +kernel]
  simp only [List.all_append,start_52_0,start_52_2,start_52_4,start_52_6,Bool.and_self]

theorem start_60_0 : (List.range' 480 2).all startCheck=true := by decide +kernel

theorem start_60_2 : (List.range' 482 2).all startCheck=true := by decide +kernel

theorem start_60_4 : (List.range' 484 2).all startCheck=true := by decide +kernel

theorem start_60_6 : (List.range' 486 2).all startCheck=true := by decide +kernel

theorem start_60 : (List.range' 480 8).all startCheck=true := by
  rw [show List.range' 480 8=List.range' 480 2 ++ List.range' 482 2 ++ List.range' 484 2 ++ List.range' 486 2 by decide +kernel]
  simp only [List.all_append,start_60_0,start_60_2,start_60_4,start_60_6,Bool.and_self]

end Classification.Octal.Cubic

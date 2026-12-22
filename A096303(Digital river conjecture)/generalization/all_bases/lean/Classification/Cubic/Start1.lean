import Classification.Cubic.Data

namespace Classification.Octal.Cubic

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

theorem start_1_0 : (List.range' 8 2).all startCheck=true := by decide +kernel

theorem start_1_2 : (List.range' 10 2).all startCheck=true := by decide +kernel

theorem start_1_4 : (List.range' 12 2).all startCheck=true := by decide +kernel

theorem start_1_6 : (List.range' 14 2).all startCheck=true := by decide +kernel

theorem start_1 : (List.range' 8 8).all startCheck=true := by
  rw [show List.range' 8 8=List.range' 8 2 ++ List.range' 10 2 ++ List.range' 12 2 ++ List.range' 14 2 by decide +kernel]
  simp only [List.all_append,start_1_0,start_1_2,start_1_4,start_1_6,Bool.and_self]

theorem start_9_0 : (List.range' 72 2).all startCheck=true := by decide +kernel

theorem start_9_2 : (List.range' 74 2).all startCheck=true := by decide +kernel

theorem start_9_4 : (List.range' 76 2).all startCheck=true := by decide +kernel

theorem start_9_6 : (List.range' 78 2).all startCheck=true := by decide +kernel

theorem start_9 : (List.range' 72 8).all startCheck=true := by
  rw [show List.range' 72 8=List.range' 72 2 ++ List.range' 74 2 ++ List.range' 76 2 ++ List.range' 78 2 by decide +kernel]
  simp only [List.all_append,start_9_0,start_9_2,start_9_4,start_9_6,Bool.and_self]

theorem start_17_0 : (List.range' 136 2).all startCheck=true := by decide +kernel

theorem start_17_2 : (List.range' 138 2).all startCheck=true := by decide +kernel

theorem start_17_4 : (List.range' 140 2).all startCheck=true := by decide +kernel

theorem start_17_6 : (List.range' 142 2).all startCheck=true := by decide +kernel

theorem start_17 : (List.range' 136 8).all startCheck=true := by
  rw [show List.range' 136 8=List.range' 136 2 ++ List.range' 138 2 ++ List.range' 140 2 ++ List.range' 142 2 by decide +kernel]
  simp only [List.all_append,start_17_0,start_17_2,start_17_4,start_17_6,Bool.and_self]

theorem start_25_0 : (List.range' 200 2).all startCheck=true := by decide +kernel

theorem start_25_2 : (List.range' 202 2).all startCheck=true := by decide +kernel

theorem start_25_4 : (List.range' 204 2).all startCheck=true := by decide +kernel

theorem start_25_6 : (List.range' 206 2).all startCheck=true := by decide +kernel

theorem start_25 : (List.range' 200 8).all startCheck=true := by
  rw [show List.range' 200 8=List.range' 200 2 ++ List.range' 202 2 ++ List.range' 204 2 ++ List.range' 206 2 by decide +kernel]
  simp only [List.all_append,start_25_0,start_25_2,start_25_4,start_25_6,Bool.and_self]

theorem start_33_0 : (List.range' 264 2).all startCheck=true := by decide +kernel

theorem start_33_2 : (List.range' 266 2).all startCheck=true := by decide +kernel

theorem start_33_4 : (List.range' 268 2).all startCheck=true := by decide +kernel

theorem start_33_6 : (List.range' 270 2).all startCheck=true := by decide +kernel

theorem start_33 : (List.range' 264 8).all startCheck=true := by
  rw [show List.range' 264 8=List.range' 264 2 ++ List.range' 266 2 ++ List.range' 268 2 ++ List.range' 270 2 by decide +kernel]
  simp only [List.all_append,start_33_0,start_33_2,start_33_4,start_33_6,Bool.and_self]

theorem start_41_0 : (List.range' 328 2).all startCheck=true := by decide +kernel

theorem start_41_2 : (List.range' 330 2).all startCheck=true := by decide +kernel

theorem start_41_4 : (List.range' 332 2).all startCheck=true := by decide +kernel

theorem start_41_6 : (List.range' 334 2).all startCheck=true := by decide +kernel

theorem start_41 : (List.range' 328 8).all startCheck=true := by
  rw [show List.range' 328 8=List.range' 328 2 ++ List.range' 330 2 ++ List.range' 332 2 ++ List.range' 334 2 by decide +kernel]
  simp only [List.all_append,start_41_0,start_41_2,start_41_4,start_41_6,Bool.and_self]

theorem start_49_0 : (List.range' 392 2).all startCheck=true := by decide +kernel

theorem start_49_2 : (List.range' 394 2).all startCheck=true := by decide +kernel

theorem start_49_4 : (List.range' 396 2).all startCheck=true := by decide +kernel

theorem start_49_6 : (List.range' 398 2).all startCheck=true := by decide +kernel

theorem start_49 : (List.range' 392 8).all startCheck=true := by
  rw [show List.range' 392 8=List.range' 392 2 ++ List.range' 394 2 ++ List.range' 396 2 ++ List.range' 398 2 by decide +kernel]
  simp only [List.all_append,start_49_0,start_49_2,start_49_4,start_49_6,Bool.and_self]

theorem start_57_0 : (List.range' 456 2).all startCheck=true := by decide +kernel

theorem start_57_2 : (List.range' 458 2).all startCheck=true := by decide +kernel

theorem start_57_4 : (List.range' 460 2).all startCheck=true := by decide +kernel

theorem start_57_6 : (List.range' 462 2).all startCheck=true := by decide +kernel

theorem start_57 : (List.range' 456 8).all startCheck=true := by
  rw [show List.range' 456 8=List.range' 456 2 ++ List.range' 458 2 ++ List.range' 460 2 ++ List.range' 462 2 by decide +kernel]
  simp only [List.all_append,start_57_0,start_57_2,start_57_4,start_57_6,Bool.and_self]

end Classification.Octal.Cubic

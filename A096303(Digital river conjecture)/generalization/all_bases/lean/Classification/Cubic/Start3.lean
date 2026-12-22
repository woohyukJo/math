import Classification.Cubic.Data

namespace Classification.Octal.Cubic

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

theorem start_3_0 : (List.range' 24 2).all startCheck=true := by decide +kernel

theorem start_3_2 : (List.range' 26 2).all startCheck=true := by decide +kernel

theorem start_3_4 : (List.range' 28 2).all startCheck=true := by decide +kernel

theorem start_3_6 : (List.range' 30 2).all startCheck=true := by decide +kernel

theorem start_3 : (List.range' 24 8).all startCheck=true := by
  rw [show List.range' 24 8=List.range' 24 2 ++ List.range' 26 2 ++ List.range' 28 2 ++ List.range' 30 2 by decide +kernel]
  simp only [List.all_append,start_3_0,start_3_2,start_3_4,start_3_6,Bool.and_self]

theorem start_11_0 : (List.range' 88 2).all startCheck=true := by decide +kernel

theorem start_11_2 : (List.range' 90 2).all startCheck=true := by decide +kernel

theorem start_11_4 : (List.range' 92 2).all startCheck=true := by decide +kernel

theorem start_11_6 : (List.range' 94 2).all startCheck=true := by decide +kernel

theorem start_11 : (List.range' 88 8).all startCheck=true := by
  rw [show List.range' 88 8=List.range' 88 2 ++ List.range' 90 2 ++ List.range' 92 2 ++ List.range' 94 2 by decide +kernel]
  simp only [List.all_append,start_11_0,start_11_2,start_11_4,start_11_6,Bool.and_self]

theorem start_19_0 : (List.range' 152 2).all startCheck=true := by decide +kernel

theorem start_19_2 : (List.range' 154 2).all startCheck=true := by decide +kernel

theorem start_19_4 : (List.range' 156 2).all startCheck=true := by decide +kernel

theorem start_19_6 : (List.range' 158 2).all startCheck=true := by decide +kernel

theorem start_19 : (List.range' 152 8).all startCheck=true := by
  rw [show List.range' 152 8=List.range' 152 2 ++ List.range' 154 2 ++ List.range' 156 2 ++ List.range' 158 2 by decide +kernel]
  simp only [List.all_append,start_19_0,start_19_2,start_19_4,start_19_6,Bool.and_self]

theorem start_27_0 : (List.range' 216 2).all startCheck=true := by decide +kernel

theorem start_27_2 : (List.range' 218 2).all startCheck=true := by decide +kernel

theorem start_27_4 : (List.range' 220 2).all startCheck=true := by decide +kernel

theorem start_27_6 : (List.range' 222 2).all startCheck=true := by decide +kernel

theorem start_27 : (List.range' 216 8).all startCheck=true := by
  rw [show List.range' 216 8=List.range' 216 2 ++ List.range' 218 2 ++ List.range' 220 2 ++ List.range' 222 2 by decide +kernel]
  simp only [List.all_append,start_27_0,start_27_2,start_27_4,start_27_6,Bool.and_self]

theorem start_35_0 : (List.range' 280 2).all startCheck=true := by decide +kernel

theorem start_35_2 : (List.range' 282 2).all startCheck=true := by decide +kernel

theorem start_35_4 : (List.range' 284 2).all startCheck=true := by decide +kernel

theorem start_35_6 : (List.range' 286 2).all startCheck=true := by decide +kernel

theorem start_35 : (List.range' 280 8).all startCheck=true := by
  rw [show List.range' 280 8=List.range' 280 2 ++ List.range' 282 2 ++ List.range' 284 2 ++ List.range' 286 2 by decide +kernel]
  simp only [List.all_append,start_35_0,start_35_2,start_35_4,start_35_6,Bool.and_self]

theorem start_43_0 : (List.range' 344 2).all startCheck=true := by decide +kernel

theorem start_43_2 : (List.range' 346 2).all startCheck=true := by decide +kernel

theorem start_43_4 : (List.range' 348 2).all startCheck=true := by decide +kernel

theorem start_43_6 : (List.range' 350 2).all startCheck=true := by decide +kernel

theorem start_43 : (List.range' 344 8).all startCheck=true := by
  rw [show List.range' 344 8=List.range' 344 2 ++ List.range' 346 2 ++ List.range' 348 2 ++ List.range' 350 2 by decide +kernel]
  simp only [List.all_append,start_43_0,start_43_2,start_43_4,start_43_6,Bool.and_self]

theorem start_51_0 : (List.range' 408 2).all startCheck=true := by decide +kernel

theorem start_51_2 : (List.range' 410 2).all startCheck=true := by decide +kernel

theorem start_51_4 : (List.range' 412 2).all startCheck=true := by decide +kernel

theorem start_51_6 : (List.range' 414 2).all startCheck=true := by decide +kernel

theorem start_51 : (List.range' 408 8).all startCheck=true := by
  rw [show List.range' 408 8=List.range' 408 2 ++ List.range' 410 2 ++ List.range' 412 2 ++ List.range' 414 2 by decide +kernel]
  simp only [List.all_append,start_51_0,start_51_2,start_51_4,start_51_6,Bool.and_self]

theorem start_59_0 : (List.range' 472 2).all startCheck=true := by decide +kernel

theorem start_59_2 : (List.range' 474 2).all startCheck=true := by decide +kernel

theorem start_59_4 : (List.range' 476 2).all startCheck=true := by decide +kernel

theorem start_59_6 : (List.range' 478 2).all startCheck=true := by decide +kernel

theorem start_59 : (List.range' 472 8).all startCheck=true := by
  rw [show List.range' 472 8=List.range' 472 2 ++ List.range' 474 2 ++ List.range' 476 2 ++ List.range' 478 2 by decide +kernel]
  simp only [List.all_append,start_59_0,start_59_2,start_59_4,start_59_6,Bool.and_self]

end Classification.Octal.Cubic

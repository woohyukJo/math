import Classification.Cubic.Data

namespace Classification.Octal.Cubic

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

theorem start_2_0 : (List.range' 16 2).all startCheck=true := by decide +kernel

theorem start_2_2 : (List.range' 18 2).all startCheck=true := by decide +kernel

theorem start_2_4 : (List.range' 20 2).all startCheck=true := by decide +kernel

theorem start_2_6 : (List.range' 22 2).all startCheck=true := by decide +kernel

theorem start_2 : (List.range' 16 8).all startCheck=true := by
  rw [show List.range' 16 8=List.range' 16 2 ++ List.range' 18 2 ++ List.range' 20 2 ++ List.range' 22 2 by decide +kernel]
  simp only [List.all_append,start_2_0,start_2_2,start_2_4,start_2_6,Bool.and_self]

theorem start_10_0 : (List.range' 80 2).all startCheck=true := by decide +kernel

theorem start_10_2 : (List.range' 82 2).all startCheck=true := by decide +kernel

theorem start_10_4 : (List.range' 84 2).all startCheck=true := by decide +kernel

theorem start_10_6 : (List.range' 86 2).all startCheck=true := by decide +kernel

theorem start_10 : (List.range' 80 8).all startCheck=true := by
  rw [show List.range' 80 8=List.range' 80 2 ++ List.range' 82 2 ++ List.range' 84 2 ++ List.range' 86 2 by decide +kernel]
  simp only [List.all_append,start_10_0,start_10_2,start_10_4,start_10_6,Bool.and_self]

theorem start_18_0 : (List.range' 144 2).all startCheck=true := by decide +kernel

theorem start_18_2 : (List.range' 146 2).all startCheck=true := by decide +kernel

theorem start_18_4 : (List.range' 148 2).all startCheck=true := by decide +kernel

theorem start_18_6 : (List.range' 150 2).all startCheck=true := by decide +kernel

theorem start_18 : (List.range' 144 8).all startCheck=true := by
  rw [show List.range' 144 8=List.range' 144 2 ++ List.range' 146 2 ++ List.range' 148 2 ++ List.range' 150 2 by decide +kernel]
  simp only [List.all_append,start_18_0,start_18_2,start_18_4,start_18_6,Bool.and_self]

theorem start_26_0 : (List.range' 208 2).all startCheck=true := by decide +kernel

theorem start_26_2 : (List.range' 210 2).all startCheck=true := by decide +kernel

theorem start_26_4 : (List.range' 212 2).all startCheck=true := by decide +kernel

theorem start_26_6 : (List.range' 214 2).all startCheck=true := by decide +kernel

theorem start_26 : (List.range' 208 8).all startCheck=true := by
  rw [show List.range' 208 8=List.range' 208 2 ++ List.range' 210 2 ++ List.range' 212 2 ++ List.range' 214 2 by decide +kernel]
  simp only [List.all_append,start_26_0,start_26_2,start_26_4,start_26_6,Bool.and_self]

theorem start_34_0 : (List.range' 272 2).all startCheck=true := by decide +kernel

theorem start_34_2 : (List.range' 274 2).all startCheck=true := by decide +kernel

theorem start_34_4 : (List.range' 276 2).all startCheck=true := by decide +kernel

theorem start_34_6 : (List.range' 278 2).all startCheck=true := by decide +kernel

theorem start_34 : (List.range' 272 8).all startCheck=true := by
  rw [show List.range' 272 8=List.range' 272 2 ++ List.range' 274 2 ++ List.range' 276 2 ++ List.range' 278 2 by decide +kernel]
  simp only [List.all_append,start_34_0,start_34_2,start_34_4,start_34_6,Bool.and_self]

theorem start_42_0 : (List.range' 336 2).all startCheck=true := by decide +kernel

theorem start_42_2 : (List.range' 338 2).all startCheck=true := by decide +kernel

theorem start_42_4 : (List.range' 340 2).all startCheck=true := by decide +kernel

theorem start_42_6 : (List.range' 342 2).all startCheck=true := by decide +kernel

theorem start_42 : (List.range' 336 8).all startCheck=true := by
  rw [show List.range' 336 8=List.range' 336 2 ++ List.range' 338 2 ++ List.range' 340 2 ++ List.range' 342 2 by decide +kernel]
  simp only [List.all_append,start_42_0,start_42_2,start_42_4,start_42_6,Bool.and_self]

theorem start_50_0 : (List.range' 400 2).all startCheck=true := by decide +kernel

theorem start_50_2 : (List.range' 402 2).all startCheck=true := by decide +kernel

theorem start_50_4 : (List.range' 404 2).all startCheck=true := by decide +kernel

theorem start_50_6 : (List.range' 406 2).all startCheck=true := by decide +kernel

theorem start_50 : (List.range' 400 8).all startCheck=true := by
  rw [show List.range' 400 8=List.range' 400 2 ++ List.range' 402 2 ++ List.range' 404 2 ++ List.range' 406 2 by decide +kernel]
  simp only [List.all_append,start_50_0,start_50_2,start_50_4,start_50_6,Bool.and_self]

theorem start_58_0 : (List.range' 464 2).all startCheck=true := by decide +kernel

theorem start_58_2 : (List.range' 466 2).all startCheck=true := by decide +kernel

theorem start_58_4 : (List.range' 468 2).all startCheck=true := by decide +kernel

theorem start_58_6 : (List.range' 470 2).all startCheck=true := by decide +kernel

theorem start_58 : (List.range' 464 8).all startCheck=true := by
  rw [show List.range' 464 8=List.range' 464 2 ++ List.range' 466 2 ++ List.range' 468 2 ++ List.range' 470 2 by decide +kernel]
  simp only [List.all_append,start_58_0,start_58_2,start_58_4,start_58_6,Bool.and_self]

end Classification.Octal.Cubic

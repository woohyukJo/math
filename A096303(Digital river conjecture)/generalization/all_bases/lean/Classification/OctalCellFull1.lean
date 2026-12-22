import Classification.OctalCellData
namespace Classification.Octal.Cell

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

theorem full1_0 : (List.range' 0 8).all (fullCheck 1)=true := by decide +kernel

theorem full1_1 : (List.range' 8 8).all (fullCheck 1)=true := by decide +kernel

theorem full1_2 : (List.range' 16 8).all (fullCheck 1)=true := by decide +kernel

theorem full1_3 : (List.range' 24 8).all (fullCheck 1)=true := by decide +kernel

theorem full1_4 : (List.range' 32 8).all (fullCheck 1)=true := by decide +kernel

theorem full1_5 : (List.range' 40 8).all (fullCheck 1)=true := by decide +kernel

theorem full1_6 : (List.range' 48 8).all (fullCheck 1)=true := by decide +kernel

theorem full1_7 : (List.range' 56 8).all (fullCheck 1)=true := by decide +kernel

theorem full1_8 : (List.range' 64 8).all (fullCheck 1)=true := by decide +kernel

theorem full1_9 : (List.range' 72 8).all (fullCheck 1)=true := by decide +kernel

theorem full1_10 : (List.range' 80 8).all (fullCheck 1)=true := by decide +kernel

theorem full1_11 : (List.range' 88 8).all (fullCheck 1)=true := by decide +kernel

theorem full1_12 : (List.range' 96 8).all (fullCheck 1)=true := by decide +kernel

theorem full1_13 : (List.range' 104 8).all (fullCheck 1)=true := by decide +kernel

theorem full1_14 : (List.range' 112 8).all (fullCheck 1)=true := by decide +kernel

theorem full1_15 : (List.range' 120 7).all (fullCheck 1)=true := by decide +kernel

theorem full1 : (List.range 127).all (fullCheck 1)=true := by
  have eq : List.range 127=List.range' 0 8 ++ List.range' 8 8 ++ List.range' 16 8 ++ List.range' 24 8 ++ List.range' 32 8 ++ List.range' 40 8 ++ List.range' 48 8 ++ List.range' 56 8 ++ List.range' 64 8 ++ List.range' 72 8 ++ List.range' 80 8 ++ List.range' 88 8 ++ List.range' 96 8 ++ List.range' 104 8 ++ List.range' 112 8 ++ List.range' 120 7 := by decide +kernel
  rw [eq]
  simp only [List.all_append,full1_0,full1_1,full1_2,full1_3,full1_4,full1_5,full1_6,full1_7,full1_8,full1_9,full1_10,full1_11,full1_12,full1_13,full1_14,full1_15, Bool.and_self]

end Classification.Octal.Cell

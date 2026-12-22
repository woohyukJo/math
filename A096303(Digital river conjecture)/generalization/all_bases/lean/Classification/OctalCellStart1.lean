import Classification.OctalCellData
namespace Classification.Octal.Cell

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

theorem start1_0 : (List.range' 0 16).all (startCheck 1)=true := by decide +kernel

theorem start1_1 : (List.range' 16 16).all (startCheck 1)=true := by decide +kernel

theorem start1_2 : (List.range' 32 16).all (startCheck 1)=true := by decide +kernel

theorem start1_3 : (List.range' 48 16).all (startCheck 1)=true := by decide +kernel

theorem start1_4 : (List.range' 64 1).all (startCheck 1)=true := by decide +kernel

theorem start1 : (List.range 65).all (startCheck 1)=true := by
  have eq : List.range 65=List.range' 0 16 ++ List.range' 16 16 ++ List.range' 32 16 ++ List.range' 48 16 ++ List.range' 64 1 := by decide +kernel
  rw [eq]
  simp only [List.all_append,start1_0,start1_1,start1_2,start1_3,start1_4, Bool.and_self]

end Classification.Octal.Cell

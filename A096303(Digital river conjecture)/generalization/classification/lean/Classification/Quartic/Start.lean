import Classification.Quartic.Data
namespace Classification.Octal.Quartic

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

theorem start_0 : (List.range' 0 4).all (startCheck)=true := by decide +kernel

theorem start_1 : (List.range' 4 4).all (startCheck)=true := by decide +kernel

theorem start_2 : (List.range' 8 4).all (startCheck)=true := by decide +kernel

theorem start_3 : (List.range' 12 4).all (startCheck)=true := by decide +kernel

theorem start_4 : (List.range' 16 4).all (startCheck)=true := by decide +kernel

theorem start_5 : (List.range' 20 4).all (startCheck)=true := by decide +kernel

theorem start_6 : (List.range' 24 4).all (startCheck)=true := by decide +kernel

theorem start_7 : (List.range' 28 4).all (startCheck)=true := by decide +kernel

theorem start_8 : (List.range' 32 4).all (startCheck)=true := by decide +kernel

theorem start_9 : (List.range' 36 4).all (startCheck)=true := by decide +kernel

theorem start_10 : (List.range' 40 4).all (startCheck)=true := by decide +kernel

theorem start_11 : (List.range' 44 4).all (startCheck)=true := by decide +kernel

theorem start_12 : (List.range' 48 4).all (startCheck)=true := by decide +kernel

theorem start_13 : (List.range' 52 4).all (startCheck)=true := by decide +kernel

theorem start_14 : (List.range' 56 4).all (startCheck)=true := by decide +kernel

theorem start_15 : (List.range' 60 4).all (startCheck)=true := by decide +kernel

theorem start : (List.range 64).all (startCheck)=true := by
  have eq : List.range 64=List.range' 0 4 ++ List.range' 4 4 ++ List.range' 8 4 ++ List.range' 12 4 ++ List.range' 16 4 ++ List.range' 20 4 ++ List.range' 24 4 ++ List.range' 28 4 ++ List.range' 32 4 ++ List.range' 36 4 ++ List.range' 40 4 ++ List.range' 44 4 ++ List.range' 48 4 ++ List.range' 52 4 ++ List.range' 56 4 ++ List.range' 60 4 := by decide +kernel
  rw [eq]
  simp only [List.all_append,start_0,start_1,start_2,start_3,start_4,start_5,start_6,start_7,start_8,start_9,start_10,start_11,start_12,start_13,start_14,start_15, Bool.and_self]

end Classification.Octal.Quartic

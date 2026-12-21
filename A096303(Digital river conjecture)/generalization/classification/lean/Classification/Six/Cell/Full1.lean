import Classification.Six.Cell.Data

namespace Classification.Six.Cell

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 12000000

theorem full_6 : (List.range' 6 6).all fullCheck=true := by decide +kernel

theorem full_24 : (List.range' 24 6).all fullCheck=true := by decide +kernel

theorem full_42 : (List.range' 42 6).all fullCheck=true := by decide +kernel

theorem full_60 : (List.range' 60 6).all fullCheck=true := by decide +kernel

theorem full_78 : (List.range' 78 6).all fullCheck=true := by decide +kernel

theorem full_96 : (List.range' 96 6).all fullCheck=true := by decide +kernel

theorem full_114 : (List.range' 114 6).all fullCheck=true := by decide +kernel

theorem full_132 : (List.range' 132 6).all fullCheck=true := by decide +kernel

theorem full_150 : (List.range' 150 6).all fullCheck=true := by decide +kernel

end Classification.Six.Cell

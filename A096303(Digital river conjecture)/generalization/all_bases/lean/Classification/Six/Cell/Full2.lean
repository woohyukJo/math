import Classification.Six.Cell.Data

namespace Classification.Six.Cell

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 12000000

theorem full_12 : (List.range' 12 6).all fullCheck=true := by decide +kernel

theorem full_30 : (List.range' 30 6).all fullCheck=true := by decide +kernel

theorem full_48 : (List.range' 48 6).all fullCheck=true := by decide +kernel

theorem full_66 : (List.range' 66 6).all fullCheck=true := by decide +kernel

theorem full_84 : (List.range' 84 6).all fullCheck=true := by decide +kernel

theorem full_102 : (List.range' 102 6).all fullCheck=true := by decide +kernel

theorem full_120 : (List.range' 120 6).all fullCheck=true := by decide +kernel

theorem full_138 : (List.range' 138 6).all fullCheck=true := by decide +kernel

theorem full_156 : (List.range' 156 6).all fullCheck=true := by decide +kernel

end Classification.Six.Cell

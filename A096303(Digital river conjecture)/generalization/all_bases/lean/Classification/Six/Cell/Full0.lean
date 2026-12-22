import Classification.Six.Cell.Data

namespace Classification.Six.Cell

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 12000000

theorem full_0 : (List.range' 0 6).all fullCheck=true := by decide +kernel

theorem full_18 : (List.range' 18 6).all fullCheck=true := by decide +kernel

theorem full_36 : (List.range' 36 6).all fullCheck=true := by decide +kernel

theorem full_54 : (List.range' 54 6).all fullCheck=true := by decide +kernel

theorem full_72 : (List.range' 72 6).all fullCheck=true := by decide +kernel

theorem full_90 : (List.range' 90 6).all fullCheck=true := by decide +kernel

theorem full_108 : (List.range' 108 6).all fullCheck=true := by decide +kernel

theorem full_126 : (List.range' 126 6).all fullCheck=true := by decide +kernel

theorem full_144 : (List.range' 144 6).all fullCheck=true := by decide +kernel

end Classification.Six.Cell

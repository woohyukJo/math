import Classification.Seven.Cell.Data

namespace Classification.Seven.Cell

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 28000000

theorem full_0 : (List.range' 0 7).all fullCheck=true := by decide +kernel

theorem full_21 : (List.range' 21 7).all fullCheck=true := by decide +kernel

theorem full_42 : (List.range' 42 7).all fullCheck=true := by decide +kernel

theorem full_63 : (List.range' 63 7).all fullCheck=true := by decide +kernel

theorem full_84 : (List.range' 84 7).all fullCheck=true := by decide +kernel

theorem full_105 : (List.range' 105 7).all fullCheck=true := by decide +kernel

theorem full_126 : (List.range' 126 7).all fullCheck=true := by decide +kernel

end Classification.Seven.Cell

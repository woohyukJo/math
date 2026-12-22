import Classification.Seven.Cell.Data

namespace Classification.Seven.Cell

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 28000000

theorem full_7 : (List.range' 7 7).all fullCheck=true := by decide +kernel

theorem full_28 : (List.range' 28 7).all fullCheck=true := by decide +kernel

theorem full_49 : (List.range' 49 7).all fullCheck=true := by decide +kernel

theorem full_70 : (List.range' 70 7).all fullCheck=true := by decide +kernel

theorem full_91 : (List.range' 91 7).all fullCheck=true := by decide +kernel

theorem full_112 : (List.range' 112 7).all fullCheck=true := by decide +kernel

end Classification.Seven.Cell

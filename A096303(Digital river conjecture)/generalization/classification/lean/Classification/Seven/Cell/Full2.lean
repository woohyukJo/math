import Classification.Seven.Cell.Data

namespace Classification.Seven.Cell

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 28000000

theorem full_14 : (List.range' 14 7).all fullCheck=true := by decide +kernel

theorem full_35 : (List.range' 35 7).all fullCheck=true := by decide +kernel

theorem full_56 : (List.range' 56 7).all fullCheck=true := by decide +kernel

theorem full_77 : (List.range' 77 7).all fullCheck=true := by decide +kernel

theorem full_98 : (List.range' 98 7).all fullCheck=true := by decide +kernel

theorem full_119 : (List.range' 119 7).all fullCheck=true := by decide +kernel

end Classification.Seven.Cell

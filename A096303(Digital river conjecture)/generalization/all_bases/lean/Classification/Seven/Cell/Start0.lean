import Classification.Seven.Cell.Data

namespace Classification.Seven.Cell

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 28000000

theorem start_0 : (List.range' 0 7).all startCheck=true := by decide +kernel

theorem start_14 : (List.range' 14 7).all startCheck=true := by decide +kernel

theorem start_28 : (List.range' 28 7).all startCheck=true := by decide +kernel

theorem start_42 : (List.range' 42 7).all startCheck=true := by decide +kernel

end Classification.Seven.Cell

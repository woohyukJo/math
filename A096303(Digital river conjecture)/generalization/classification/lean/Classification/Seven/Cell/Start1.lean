import Classification.Seven.Cell.Data

namespace Classification.Seven.Cell

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 28000000

theorem start_7 : (List.range' 7 7).all startCheck=true := by decide +kernel

theorem start_21 : (List.range' 21 7).all startCheck=true := by decide +kernel

theorem start_35 : (List.range' 35 7).all startCheck=true := by decide +kernel

end Classification.Seven.Cell

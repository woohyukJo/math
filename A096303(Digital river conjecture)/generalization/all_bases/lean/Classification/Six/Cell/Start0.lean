import Classification.Six.Cell.Data

namespace Classification.Six.Cell

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 12000000

theorem start_0 : (List.range' 0 6).all startCheck=true := by decide +kernel

theorem start_6 : (List.range' 6 6).all startCheck=true := by decide +kernel

theorem start_12 : (List.range' 12 6).all startCheck=true := by decide +kernel

theorem start_18 : (List.range' 18 6).all startCheck=true := by decide +kernel

theorem start_24 : (List.range' 24 6).all startCheck=true := by decide +kernel

theorem start_30 : (List.range' 30 6).all startCheck=true := by decide +kernel

end Classification.Six.Cell

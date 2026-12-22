import Classification.Decimal.Cell.Data

namespace Classification.Decimal.Cell

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 12000000

theorem start_0 : (List.range' 0 2).all startCheck=true := by decide +kernel

theorem start_3 : (List.range' 6 2).all startCheck=true := by decide +kernel

theorem start_6 : (List.range' 12 2).all startCheck=true := by decide +kernel

theorem start_9 : (List.range' 18 2).all startCheck=true := by decide +kernel

theorem start_12 : (List.range' 24 2).all startCheck=true := by decide +kernel

theorem start_15 : (List.range' 30 2).all startCheck=true := by decide +kernel

theorem start_18 : (List.range' 36 2).all startCheck=true := by decide +kernel

theorem start_21 : (List.range' 42 2).all startCheck=true := by decide +kernel

theorem start_24 : (List.range' 48 2).all startCheck=true := by decide +kernel

theorem start_27 : (List.range' 54 2).all startCheck=true := by decide +kernel

theorem start_30 : (List.range' 60 2).all startCheck=true := by decide +kernel

theorem start_33 : (List.range' 66 2).all startCheck=true := by decide +kernel

theorem start_36 : (List.range' 72 2).all startCheck=true := by decide +kernel

theorem start_39 : (List.range' 78 2).all startCheck=true := by decide +kernel

theorem start_42 : (List.range' 84 2).all startCheck=true := by decide +kernel

theorem start_45 : (List.range' 90 2).all startCheck=true := by decide +kernel

theorem start_48 : (List.range' 96 2).all startCheck=true := by decide +kernel

end Classification.Decimal.Cell

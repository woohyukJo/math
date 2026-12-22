import Classification.Decimal.Cell.Data

namespace Classification.Decimal.Cell

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 12000000

theorem start_1 : (List.range' 2 2).all startCheck=true := by decide +kernel

theorem start_4 : (List.range' 8 2).all startCheck=true := by decide +kernel

theorem start_7 : (List.range' 14 2).all startCheck=true := by decide +kernel

theorem start_10 : (List.range' 20 2).all startCheck=true := by decide +kernel

theorem start_13 : (List.range' 26 2).all startCheck=true := by decide +kernel

theorem start_16 : (List.range' 32 2).all startCheck=true := by decide +kernel

theorem start_19 : (List.range' 38 2).all startCheck=true := by decide +kernel

theorem start_22 : (List.range' 44 2).all startCheck=true := by decide +kernel

theorem start_25 : (List.range' 50 2).all startCheck=true := by decide +kernel

theorem start_28 : (List.range' 56 2).all startCheck=true := by decide +kernel

theorem start_31 : (List.range' 62 2).all startCheck=true := by decide +kernel

theorem start_34 : (List.range' 68 2).all startCheck=true := by decide +kernel

theorem start_37 : (List.range' 74 2).all startCheck=true := by decide +kernel

theorem start_40 : (List.range' 80 2).all startCheck=true := by decide +kernel

theorem start_43 : (List.range' 86 2).all startCheck=true := by decide +kernel

theorem start_46 : (List.range' 92 2).all startCheck=true := by decide +kernel

theorem start_49 : (List.range' 98 2).all startCheck=true := by decide +kernel

end Classification.Decimal.Cell

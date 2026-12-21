import Classification.Decimal.Cell.Data

namespace Classification.Decimal.Cell

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 12000000

theorem start_2 : (List.range' 4 2).all startCheck=true := by decide +kernel

theorem start_5 : (List.range' 10 2).all startCheck=true := by decide +kernel

theorem start_8 : (List.range' 16 2).all startCheck=true := by decide +kernel

theorem start_11 : (List.range' 22 2).all startCheck=true := by decide +kernel

theorem start_14 : (List.range' 28 2).all startCheck=true := by decide +kernel

theorem start_17 : (List.range' 34 2).all startCheck=true := by decide +kernel

theorem start_20 : (List.range' 40 2).all startCheck=true := by decide +kernel

theorem start_23 : (List.range' 46 2).all startCheck=true := by decide +kernel

theorem start_26 : (List.range' 52 2).all startCheck=true := by decide +kernel

theorem start_29 : (List.range' 58 2).all startCheck=true := by decide +kernel

theorem start_32 : (List.range' 64 2).all startCheck=true := by decide +kernel

theorem start_35 : (List.range' 70 2).all startCheck=true := by decide +kernel

theorem start_38 : (List.range' 76 2).all startCheck=true := by decide +kernel

theorem start_41 : (List.range' 82 2).all startCheck=true := by decide +kernel

theorem start_44 : (List.range' 88 2).all startCheck=true := by decide +kernel

theorem start_47 : (List.range' 94 2).all startCheck=true := by decide +kernel

end Classification.Decimal.Cell

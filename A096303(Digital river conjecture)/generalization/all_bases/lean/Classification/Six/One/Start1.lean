import Classification.Six.One.Data

namespace Classification.Six.One

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 24000000

theorem start_3 : (List.range' 3 3).all startCheck=true := by decide +kernel

theorem start_9 : (List.range' 9 3).all startCheck=true := by decide +kernel

theorem start_15 : (List.range' 15 3).all startCheck=true := by decide +kernel

theorem start_21 : (List.range' 21 3).all startCheck=true := by decide +kernel

theorem start_27 : (List.range' 27 3).all startCheck=true := by decide +kernel

theorem start_33 : (List.range' 33 3).all startCheck=true := by decide +kernel

end Classification.Six.One

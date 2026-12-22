import Classification.Six.One.Data

namespace Classification.Six.One

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 24000000

theorem start_0 : (List.range' 0 3).all startCheck=true := by decide +kernel

theorem start_6 : (List.range' 6 3).all startCheck=true := by decide +kernel

theorem start_12 : (List.range' 12 3).all startCheck=true := by decide +kernel

theorem start_18 : (List.range' 18 3).all startCheck=true := by decide +kernel

theorem start_24 : (List.range' 24 3).all startCheck=true := by decide +kernel

theorem start_30 : (List.range' 30 3).all startCheck=true := by decide +kernel

end Classification.Six.One

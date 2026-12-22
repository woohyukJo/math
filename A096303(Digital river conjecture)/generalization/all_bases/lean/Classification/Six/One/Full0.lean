import Classification.Six.One.Data

namespace Classification.Six.One

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 24000000

theorem full_0 : (List.range' 0 36).all fullCheck=true := by decide +kernel

theorem full_144 : (List.range' 144 36).all fullCheck=true := by decide +kernel

theorem full_288 : (List.range' 288 36).all fullCheck=true := by decide +kernel

theorem full_432 : (List.range' 432 36).all fullCheck=true := by decide +kernel

theorem full_576 : (List.range' 576 36).all fullCheck=true := by decide +kernel

theorem full_720 : (List.range' 720 36).all fullCheck=true := by decide +kernel

theorem full_864 : (List.range' 864 36).all fullCheck=true := by decide +kernel

theorem full_1008 : (List.range' 1008 36).all fullCheck=true := by decide +kernel

theorem full_1152 : (List.range' 1152 36).all fullCheck=true := by decide +kernel

end Classification.Six.One

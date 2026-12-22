import Classification.Six.One.Data

namespace Classification.Six.One

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 24000000

theorem full_36 : (List.range' 36 36).all fullCheck=true := by decide +kernel

theorem full_180 : (List.range' 180 36).all fullCheck=true := by decide +kernel

theorem full_324 : (List.range' 324 36).all fullCheck=true := by decide +kernel

theorem full_468 : (List.range' 468 36).all fullCheck=true := by decide +kernel

theorem full_612 : (List.range' 612 36).all fullCheck=true := by decide +kernel

theorem full_756 : (List.range' 756 36).all fullCheck=true := by decide +kernel

theorem full_900 : (List.range' 900 36).all fullCheck=true := by decide +kernel

theorem full_1044 : (List.range' 1044 36).all fullCheck=true := by decide +kernel

theorem full_1188 : (List.range' 1188 36).all fullCheck=true := by decide +kernel

end Classification.Six.One

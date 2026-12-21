import Classification.Six.One.Data

namespace Classification.Six.One

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 24000000

theorem full_72 : (List.range' 72 36).all fullCheck=true := by decide +kernel

theorem full_216 : (List.range' 216 36).all fullCheck=true := by decide +kernel

theorem full_360 : (List.range' 360 36).all fullCheck=true := by decide +kernel

theorem full_504 : (List.range' 504 36).all fullCheck=true := by decide +kernel

theorem full_648 : (List.range' 648 36).all fullCheck=true := by decide +kernel

theorem full_792 : (List.range' 792 36).all fullCheck=true := by decide +kernel

theorem full_936 : (List.range' 936 36).all fullCheck=true := by decide +kernel

theorem full_1080 : (List.range' 1080 36).all fullCheck=true := by decide +kernel

theorem full_1224 : (List.range' 1224 36).all fullCheck=true := by decide +kernel

end Classification.Six.One

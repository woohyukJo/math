import Classification.Six.One.Data

namespace Classification.Six.One

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 24000000

theorem full_108 : (List.range' 108 36).all fullCheck=true := by decide +kernel

theorem full_252 : (List.range' 252 36).all fullCheck=true := by decide +kernel

theorem full_396 : (List.range' 396 36).all fullCheck=true := by decide +kernel

theorem full_540 : (List.range' 540 36).all fullCheck=true := by decide +kernel

theorem full_684 : (List.range' 684 36).all fullCheck=true := by decide +kernel

theorem full_828 : (List.range' 828 36).all fullCheck=true := by decide +kernel

theorem full_972 : (List.range' 972 36).all fullCheck=true := by decide +kernel

theorem full_1116 : (List.range' 1116 36).all fullCheck=true := by decide +kernel

theorem full_1260 : (List.range' 1260 36).all fullCheck=true := by decide +kernel

end Classification.Six.One

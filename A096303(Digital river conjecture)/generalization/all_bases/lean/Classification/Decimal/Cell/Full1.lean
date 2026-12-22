import Classification.Decimal.Cell.Data

namespace Classification.Decimal.Cell

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 12000000

theorem full_1 : (List.range' 2 2).all fullCheck=true := by decide +kernel

theorem full_8 : (List.range' 16 2).all fullCheck=true := by decide +kernel

theorem full_15 : (List.range' 30 2).all fullCheck=true := by decide +kernel

theorem full_22 : (List.range' 44 2).all fullCheck=true := by decide +kernel

theorem full_29 : (List.range' 58 2).all fullCheck=true := by decide +kernel

theorem full_36 : (List.range' 72 2).all fullCheck=true := by decide +kernel

theorem full_43 : (List.range' 86 2).all fullCheck=true := by decide +kernel

theorem full_50 : (List.range' 100 2).all fullCheck=true := by decide +kernel

theorem full_57 : (List.range' 114 2).all fullCheck=true := by decide +kernel

theorem full_64 : (List.range' 128 2).all fullCheck=true := by decide +kernel

theorem full_71 : (List.range' 142 2).all fullCheck=true := by decide +kernel

theorem full_78 : (List.range' 156 2).all fullCheck=true := by decide +kernel

theorem full_85 : (List.range' 170 2).all fullCheck=true := by decide +kernel

theorem full_92 : (List.range' 184 2).all fullCheck=true := by decide +kernel

theorem full_99 : (List.range' 198 2).all fullCheck=true := by decide +kernel

theorem full_106 : (List.range' 212 2).all fullCheck=true := by decide +kernel

theorem full_113 : (List.range' 226 2).all fullCheck=true := by decide +kernel

theorem full_120 : (List.range' 240 2).all fullCheck=true := by decide +kernel

theorem full_127 : (List.range' 254 2).all fullCheck=true := by decide +kernel

theorem full_134 : (List.range' 268 2).all fullCheck=true := by decide +kernel

theorem full_141 : (List.range' 282 2).all fullCheck=true := by decide +kernel

theorem full_148 : (List.range' 296 2).all fullCheck=true := by decide +kernel

theorem full_155 : (List.range' 310 2).all fullCheck=true := by decide +kernel

theorem full_162 : (List.range' 324 2).all fullCheck=true := by decide +kernel

theorem full_169 : (List.range' 338 2).all fullCheck=true := by decide +kernel

theorem full_176 : (List.range' 352 2).all fullCheck=true := by decide +kernel

theorem full_183 : (List.range' 366 2).all fullCheck=true := by decide +kernel

theorem full_190 : (List.range' 380 2).all fullCheck=true := by decide +kernel

theorem full_197 : (List.range' 394 2).all fullCheck=true := by decide +kernel

theorem full_204 : (List.range' 408 2).all fullCheck=true := by decide +kernel

end Classification.Decimal.Cell

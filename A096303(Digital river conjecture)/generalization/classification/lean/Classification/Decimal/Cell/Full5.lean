import Classification.Decimal.Cell.Data

namespace Classification.Decimal.Cell

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 12000000

theorem full_5 : (List.range' 10 2).all fullCheck=true := by decide +kernel

theorem full_12 : (List.range' 24 2).all fullCheck=true := by decide +kernel

theorem full_19 : (List.range' 38 2).all fullCheck=true := by decide +kernel

theorem full_26 : (List.range' 52 2).all fullCheck=true := by decide +kernel

theorem full_33 : (List.range' 66 2).all fullCheck=true := by decide +kernel

theorem full_40 : (List.range' 80 2).all fullCheck=true := by decide +kernel

theorem full_47 : (List.range' 94 2).all fullCheck=true := by decide +kernel

theorem full_54 : (List.range' 108 2).all fullCheck=true := by decide +kernel

theorem full_61 : (List.range' 122 2).all fullCheck=true := by decide +kernel

theorem full_68 : (List.range' 136 2).all fullCheck=true := by decide +kernel

theorem full_75 : (List.range' 150 2).all fullCheck=true := by decide +kernel

theorem full_82 : (List.range' 164 2).all fullCheck=true := by decide +kernel

theorem full_89 : (List.range' 178 2).all fullCheck=true := by decide +kernel

theorem full_96 : (List.range' 192 2).all fullCheck=true := by decide +kernel

theorem full_103 : (List.range' 206 2).all fullCheck=true := by decide +kernel

theorem full_110 : (List.range' 220 2).all fullCheck=true := by decide +kernel

theorem full_117 : (List.range' 234 2).all fullCheck=true := by decide +kernel

theorem full_124 : (List.range' 248 2).all fullCheck=true := by decide +kernel

theorem full_131 : (List.range' 262 2).all fullCheck=true := by decide +kernel

theorem full_138 : (List.range' 276 2).all fullCheck=true := by decide +kernel

theorem full_145 : (List.range' 290 2).all fullCheck=true := by decide +kernel

theorem full_152 : (List.range' 304 2).all fullCheck=true := by decide +kernel

theorem full_159 : (List.range' 318 2).all fullCheck=true := by decide +kernel

theorem full_166 : (List.range' 332 2).all fullCheck=true := by decide +kernel

theorem full_173 : (List.range' 346 2).all fullCheck=true := by decide +kernel

theorem full_180 : (List.range' 360 2).all fullCheck=true := by decide +kernel

theorem full_187 : (List.range' 374 2).all fullCheck=true := by decide +kernel

theorem full_194 : (List.range' 388 2).all fullCheck=true := by decide +kernel

theorem full_201 : (List.range' 402 2).all fullCheck=true := by decide +kernel

end Classification.Decimal.Cell

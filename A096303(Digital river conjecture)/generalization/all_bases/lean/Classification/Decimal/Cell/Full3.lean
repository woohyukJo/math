import Classification.Decimal.Cell.Data

namespace Classification.Decimal.Cell

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 12000000

theorem full_3 : (List.range' 6 2).all fullCheck=true := by decide +kernel

theorem full_10 : (List.range' 20 2).all fullCheck=true := by decide +kernel

theorem full_17 : (List.range' 34 2).all fullCheck=true := by decide +kernel

theorem full_24 : (List.range' 48 2).all fullCheck=true := by decide +kernel

theorem full_31 : (List.range' 62 2).all fullCheck=true := by decide +kernel

theorem full_38 : (List.range' 76 2).all fullCheck=true := by decide +kernel

theorem full_45 : (List.range' 90 2).all fullCheck=true := by decide +kernel

theorem full_52 : (List.range' 104 2).all fullCheck=true := by decide +kernel

theorem full_59 : (List.range' 118 2).all fullCheck=true := by decide +kernel

theorem full_66 : (List.range' 132 2).all fullCheck=true := by decide +kernel

theorem full_73 : (List.range' 146 2).all fullCheck=true := by decide +kernel

theorem full_80 : (List.range' 160 2).all fullCheck=true := by decide +kernel

theorem full_87 : (List.range' 174 2).all fullCheck=true := by decide +kernel

theorem full_94 : (List.range' 188 2).all fullCheck=true := by decide +kernel

theorem full_101 : (List.range' 202 2).all fullCheck=true := by decide +kernel

theorem full_108 : (List.range' 216 2).all fullCheck=true := by decide +kernel

theorem full_115 : (List.range' 230 2).all fullCheck=true := by decide +kernel

theorem full_122 : (List.range' 244 2).all fullCheck=true := by decide +kernel

theorem full_129 : (List.range' 258 2).all fullCheck=true := by decide +kernel

theorem full_136 : (List.range' 272 2).all fullCheck=true := by decide +kernel

theorem full_143 : (List.range' 286 2).all fullCheck=true := by decide +kernel

theorem full_150 : (List.range' 300 2).all fullCheck=true := by decide +kernel

theorem full_157 : (List.range' 314 2).all fullCheck=true := by decide +kernel

theorem full_164 : (List.range' 328 2).all fullCheck=true := by decide +kernel

theorem full_171 : (List.range' 342 2).all fullCheck=true := by decide +kernel

theorem full_178 : (List.range' 356 2).all fullCheck=true := by decide +kernel

theorem full_185 : (List.range' 370 2).all fullCheck=true := by decide +kernel

theorem full_192 : (List.range' 384 2).all fullCheck=true := by decide +kernel

theorem full_199 : (List.range' 398 2).all fullCheck=true := by decide +kernel

theorem full_206 : (List.range' 412 2).all fullCheck=true := by decide +kernel

end Classification.Decimal.Cell

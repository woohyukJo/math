import Classification.Decimal.Cell.Data

namespace Classification.Decimal.Cell

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 12000000

theorem full_2 : (List.range' 4 2).all fullCheck=true := by decide +kernel

theorem full_9 : (List.range' 18 2).all fullCheck=true := by decide +kernel

theorem full_16 : (List.range' 32 2).all fullCheck=true := by decide +kernel

theorem full_23 : (List.range' 46 2).all fullCheck=true := by decide +kernel

theorem full_30 : (List.range' 60 2).all fullCheck=true := by decide +kernel

theorem full_37 : (List.range' 74 2).all fullCheck=true := by decide +kernel

theorem full_44 : (List.range' 88 2).all fullCheck=true := by decide +kernel

theorem full_51 : (List.range' 102 2).all fullCheck=true := by decide +kernel

theorem full_58 : (List.range' 116 2).all fullCheck=true := by decide +kernel

theorem full_65 : (List.range' 130 2).all fullCheck=true := by decide +kernel

theorem full_72 : (List.range' 144 2).all fullCheck=true := by decide +kernel

theorem full_79 : (List.range' 158 2).all fullCheck=true := by decide +kernel

theorem full_86 : (List.range' 172 2).all fullCheck=true := by decide +kernel

theorem full_93 : (List.range' 186 2).all fullCheck=true := by decide +kernel

theorem full_100 : (List.range' 200 2).all fullCheck=true := by decide +kernel

theorem full_107 : (List.range' 214 2).all fullCheck=true := by decide +kernel

theorem full_114 : (List.range' 228 2).all fullCheck=true := by decide +kernel

theorem full_121 : (List.range' 242 2).all fullCheck=true := by decide +kernel

theorem full_128 : (List.range' 256 2).all fullCheck=true := by decide +kernel

theorem full_135 : (List.range' 270 2).all fullCheck=true := by decide +kernel

theorem full_142 : (List.range' 284 2).all fullCheck=true := by decide +kernel

theorem full_149 : (List.range' 298 2).all fullCheck=true := by decide +kernel

theorem full_156 : (List.range' 312 2).all fullCheck=true := by decide +kernel

theorem full_163 : (List.range' 326 2).all fullCheck=true := by decide +kernel

theorem full_170 : (List.range' 340 2).all fullCheck=true := by decide +kernel

theorem full_177 : (List.range' 354 2).all fullCheck=true := by decide +kernel

theorem full_184 : (List.range' 368 2).all fullCheck=true := by decide +kernel

theorem full_191 : (List.range' 382 2).all fullCheck=true := by decide +kernel

theorem full_198 : (List.range' 396 2).all fullCheck=true := by decide +kernel

theorem full_205 : (List.range' 410 2).all fullCheck=true := by decide +kernel

end Classification.Decimal.Cell

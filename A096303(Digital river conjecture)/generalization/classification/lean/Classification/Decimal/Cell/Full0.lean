import Classification.Decimal.Cell.Data

namespace Classification.Decimal.Cell

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 12000000

theorem full_0 : (List.range' 0 2).all fullCheck=true := by decide +kernel

theorem full_7 : (List.range' 14 2).all fullCheck=true := by decide +kernel

theorem full_14 : (List.range' 28 2).all fullCheck=true := by decide +kernel

theorem full_21 : (List.range' 42 2).all fullCheck=true := by decide +kernel

theorem full_28 : (List.range' 56 2).all fullCheck=true := by decide +kernel

theorem full_35 : (List.range' 70 2).all fullCheck=true := by decide +kernel

theorem full_42 : (List.range' 84 2).all fullCheck=true := by decide +kernel

theorem full_49 : (List.range' 98 2).all fullCheck=true := by decide +kernel

theorem full_56 : (List.range' 112 2).all fullCheck=true := by decide +kernel

theorem full_63 : (List.range' 126 2).all fullCheck=true := by decide +kernel

theorem full_70 : (List.range' 140 2).all fullCheck=true := by decide +kernel

theorem full_77 : (List.range' 154 2).all fullCheck=true := by decide +kernel

theorem full_84 : (List.range' 168 2).all fullCheck=true := by decide +kernel

theorem full_91 : (List.range' 182 2).all fullCheck=true := by decide +kernel

theorem full_98 : (List.range' 196 2).all fullCheck=true := by decide +kernel

theorem full_105 : (List.range' 210 2).all fullCheck=true := by decide +kernel

theorem full_112 : (List.range' 224 2).all fullCheck=true := by decide +kernel

theorem full_119 : (List.range' 238 2).all fullCheck=true := by decide +kernel

theorem full_126 : (List.range' 252 2).all fullCheck=true := by decide +kernel

theorem full_133 : (List.range' 266 2).all fullCheck=true := by decide +kernel

theorem full_140 : (List.range' 280 2).all fullCheck=true := by decide +kernel

theorem full_147 : (List.range' 294 2).all fullCheck=true := by decide +kernel

theorem full_154 : (List.range' 308 2).all fullCheck=true := by decide +kernel

theorem full_161 : (List.range' 322 2).all fullCheck=true := by decide +kernel

theorem full_168 : (List.range' 336 2).all fullCheck=true := by decide +kernel

theorem full_175 : (List.range' 350 2).all fullCheck=true := by decide +kernel

theorem full_182 : (List.range' 364 2).all fullCheck=true := by decide +kernel

theorem full_189 : (List.range' 378 2).all fullCheck=true := by decide +kernel

theorem full_196 : (List.range' 392 2).all fullCheck=true := by decide +kernel

theorem full_203 : (List.range' 406 2).all fullCheck=true := by decide +kernel

end Classification.Decimal.Cell

import Classification.Decimal.Cell.Start0
import Classification.Decimal.Cell.Start1
import Classification.Decimal.Cell.Start2
import Classification.Decimal.Cell.Full0
import Classification.Decimal.Cell.Full1
import Classification.Decimal.Cell.Full2
import Classification.Decimal.Cell.Full3
import Classification.Decimal.Cell.Full4
import Classification.Decimal.Cell.Full5
import Classification.Decimal.Cell.Full6
import Classification.Decimal.Cell.Account

namespace Classification.Decimal.Cell

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem start : (List.range 100).all startCheck=true := by
  have e : List.range 100=
    List.range' 0 2 ++
    List.range' 2 2 ++
    List.range' 4 2 ++
    List.range' 6 2 ++
    List.range' 8 2 ++
    List.range' 10 2 ++
    List.range' 12 2 ++
    List.range' 14 2 ++
    List.range' 16 2 ++
    List.range' 18 2 ++
    List.range' 20 2 ++
    List.range' 22 2 ++
    List.range' 24 2 ++
    List.range' 26 2 ++
    List.range' 28 2 ++
    List.range' 30 2 ++
    List.range' 32 2 ++
    List.range' 34 2 ++
    List.range' 36 2 ++
    List.range' 38 2 ++
    List.range' 40 2 ++
    List.range' 42 2 ++
    List.range' 44 2 ++
    List.range' 46 2 ++
    List.range' 48 2 ++
    List.range' 50 2 ++
    List.range' 52 2 ++
    List.range' 54 2 ++
    List.range' 56 2 ++
    List.range' 58 2 ++
    List.range' 60 2 ++
    List.range' 62 2 ++
    List.range' 64 2 ++
    List.range' 66 2 ++
    List.range' 68 2 ++
    List.range' 70 2 ++
    List.range' 72 2 ++
    List.range' 74 2 ++
    List.range' 76 2 ++
    List.range' 78 2 ++
    List.range' 80 2 ++
    List.range' 82 2 ++
    List.range' 84 2 ++
    List.range' 86 2 ++
    List.range' 88 2 ++
    List.range' 90 2 ++
    List.range' 92 2 ++
    List.range' 94 2 ++
    List.range' 96 2 ++
    List.range' 98 2 := by decide +kernel
  rw [e]
  simp only [List.all_append,
    start_0,start_1,start_2,start_3,start_4,start_5,start_6,start_7,start_8,start_9,start_10,start_11,start_12,start_13,start_14,start_15,start_16,start_17,start_18,start_19,start_20,start_21,start_22,start_23,start_24,start_25,start_26,start_27,start_28,start_29,start_30,start_31,start_32,start_33,start_34,start_35,start_36,start_37,start_38,start_39,start_40,start_41,start_42,start_43,start_44,start_45,start_46,start_47,start_48,start_49,Bool.and_self]

theorem full : (List.range 416).all fullCheck=true := by
  have e : List.range 416=
    List.range' 0 2 ++
    List.range' 2 2 ++
    List.range' 4 2 ++
    List.range' 6 2 ++
    List.range' 8 2 ++
    List.range' 10 2 ++
    List.range' 12 2 ++
    List.range' 14 2 ++
    List.range' 16 2 ++
    List.range' 18 2 ++
    List.range' 20 2 ++
    List.range' 22 2 ++
    List.range' 24 2 ++
    List.range' 26 2 ++
    List.range' 28 2 ++
    List.range' 30 2 ++
    List.range' 32 2 ++
    List.range' 34 2 ++
    List.range' 36 2 ++
    List.range' 38 2 ++
    List.range' 40 2 ++
    List.range' 42 2 ++
    List.range' 44 2 ++
    List.range' 46 2 ++
    List.range' 48 2 ++
    List.range' 50 2 ++
    List.range' 52 2 ++
    List.range' 54 2 ++
    List.range' 56 2 ++
    List.range' 58 2 ++
    List.range' 60 2 ++
    List.range' 62 2 ++
    List.range' 64 2 ++
    List.range' 66 2 ++
    List.range' 68 2 ++
    List.range' 70 2 ++
    List.range' 72 2 ++
    List.range' 74 2 ++
    List.range' 76 2 ++
    List.range' 78 2 ++
    List.range' 80 2 ++
    List.range' 82 2 ++
    List.range' 84 2 ++
    List.range' 86 2 ++
    List.range' 88 2 ++
    List.range' 90 2 ++
    List.range' 92 2 ++
    List.range' 94 2 ++
    List.range' 96 2 ++
    List.range' 98 2 ++
    List.range' 100 2 ++
    List.range' 102 2 ++
    List.range' 104 2 ++
    List.range' 106 2 ++
    List.range' 108 2 ++
    List.range' 110 2 ++
    List.range' 112 2 ++
    List.range' 114 2 ++
    List.range' 116 2 ++
    List.range' 118 2 ++
    List.range' 120 2 ++
    List.range' 122 2 ++
    List.range' 124 2 ++
    List.range' 126 2 ++
    List.range' 128 2 ++
    List.range' 130 2 ++
    List.range' 132 2 ++
    List.range' 134 2 ++
    List.range' 136 2 ++
    List.range' 138 2 ++
    List.range' 140 2 ++
    List.range' 142 2 ++
    List.range' 144 2 ++
    List.range' 146 2 ++
    List.range' 148 2 ++
    List.range' 150 2 ++
    List.range' 152 2 ++
    List.range' 154 2 ++
    List.range' 156 2 ++
    List.range' 158 2 ++
    List.range' 160 2 ++
    List.range' 162 2 ++
    List.range' 164 2 ++
    List.range' 166 2 ++
    List.range' 168 2 ++
    List.range' 170 2 ++
    List.range' 172 2 ++
    List.range' 174 2 ++
    List.range' 176 2 ++
    List.range' 178 2 ++
    List.range' 180 2 ++
    List.range' 182 2 ++
    List.range' 184 2 ++
    List.range' 186 2 ++
    List.range' 188 2 ++
    List.range' 190 2 ++
    List.range' 192 2 ++
    List.range' 194 2 ++
    List.range' 196 2 ++
    List.range' 198 2 ++
    List.range' 200 2 ++
    List.range' 202 2 ++
    List.range' 204 2 ++
    List.range' 206 2 ++
    List.range' 208 2 ++
    List.range' 210 2 ++
    List.range' 212 2 ++
    List.range' 214 2 ++
    List.range' 216 2 ++
    List.range' 218 2 ++
    List.range' 220 2 ++
    List.range' 222 2 ++
    List.range' 224 2 ++
    List.range' 226 2 ++
    List.range' 228 2 ++
    List.range' 230 2 ++
    List.range' 232 2 ++
    List.range' 234 2 ++
    List.range' 236 2 ++
    List.range' 238 2 ++
    List.range' 240 2 ++
    List.range' 242 2 ++
    List.range' 244 2 ++
    List.range' 246 2 ++
    List.range' 248 2 ++
    List.range' 250 2 ++
    List.range' 252 2 ++
    List.range' 254 2 ++
    List.range' 256 2 ++
    List.range' 258 2 ++
    List.range' 260 2 ++
    List.range' 262 2 ++
    List.range' 264 2 ++
    List.range' 266 2 ++
    List.range' 268 2 ++
    List.range' 270 2 ++
    List.range' 272 2 ++
    List.range' 274 2 ++
    List.range' 276 2 ++
    List.range' 278 2 ++
    List.range' 280 2 ++
    List.range' 282 2 ++
    List.range' 284 2 ++
    List.range' 286 2 ++
    List.range' 288 2 ++
    List.range' 290 2 ++
    List.range' 292 2 ++
    List.range' 294 2 ++
    List.range' 296 2 ++
    List.range' 298 2 ++
    List.range' 300 2 ++
    List.range' 302 2 ++
    List.range' 304 2 ++
    List.range' 306 2 ++
    List.range' 308 2 ++
    List.range' 310 2 ++
    List.range' 312 2 ++
    List.range' 314 2 ++
    List.range' 316 2 ++
    List.range' 318 2 ++
    List.range' 320 2 ++
    List.range' 322 2 ++
    List.range' 324 2 ++
    List.range' 326 2 ++
    List.range' 328 2 ++
    List.range' 330 2 ++
    List.range' 332 2 ++
    List.range' 334 2 ++
    List.range' 336 2 ++
    List.range' 338 2 ++
    List.range' 340 2 ++
    List.range' 342 2 ++
    List.range' 344 2 ++
    List.range' 346 2 ++
    List.range' 348 2 ++
    List.range' 350 2 ++
    List.range' 352 2 ++
    List.range' 354 2 ++
    List.range' 356 2 ++
    List.range' 358 2 ++
    List.range' 360 2 ++
    List.range' 362 2 ++
    List.range' 364 2 ++
    List.range' 366 2 ++
    List.range' 368 2 ++
    List.range' 370 2 ++
    List.range' 372 2 ++
    List.range' 374 2 ++
    List.range' 376 2 ++
    List.range' 378 2 ++
    List.range' 380 2 ++
    List.range' 382 2 ++
    List.range' 384 2 ++
    List.range' 386 2 ++
    List.range' 388 2 ++
    List.range' 390 2 ++
    List.range' 392 2 ++
    List.range' 394 2 ++
    List.range' 396 2 ++
    List.range' 398 2 ++
    List.range' 400 2 ++
    List.range' 402 2 ++
    List.range' 404 2 ++
    List.range' 406 2 ++
    List.range' 408 2 ++
    List.range' 410 2 ++
    List.range' 412 2 ++
    List.range' 414 2 := by decide +kernel
  rw [e]
  simp only [List.all_append,
    full_0,full_1,full_2,full_3,full_4,full_5,full_6,full_7,full_8,full_9,full_10,full_11,full_12,full_13,full_14,full_15,full_16,full_17,full_18,full_19,full_20,full_21,full_22,full_23,full_24,full_25,full_26,full_27,full_28,full_29,full_30,full_31,full_32,full_33,full_34,full_35,full_36,full_37,full_38,full_39,full_40,full_41,full_42,full_43,full_44,full_45,full_46,full_47,full_48,full_49,full_50,full_51,full_52,full_53,full_54,full_55,full_56,full_57,full_58,full_59,full_60,full_61,full_62,full_63,full_64,full_65,full_66,full_67,full_68,full_69,full_70,full_71,full_72,full_73,full_74,full_75,full_76,full_77,full_78,full_79,full_80,full_81,full_82,full_83,full_84,full_85,full_86,full_87,full_88,full_89,full_90,full_91,full_92,full_93,full_94,full_95,full_96,full_97,full_98,full_99,full_100,full_101,full_102,full_103,full_104,full_105,full_106,full_107,full_108,full_109,full_110,full_111,full_112,full_113,full_114,full_115,full_116,full_117,full_118,full_119,full_120,full_121,full_122,full_123,full_124,full_125,full_126,full_127,full_128,full_129,full_130,full_131,full_132,full_133,full_134,full_135,full_136,full_137,full_138,full_139,full_140,full_141,full_142,full_143,full_144,full_145,full_146,full_147,full_148,full_149,full_150,full_151,full_152,full_153,full_154,full_155,full_156,full_157,full_158,full_159,full_160,full_161,full_162,full_163,full_164,full_165,full_166,full_167,full_168,full_169,full_170,full_171,full_172,full_173,full_174,full_175,full_176,full_177,full_178,full_179,full_180,full_181,full_182,full_183,full_184,full_185,full_186,full_187,full_188,full_189,full_190,full_191,full_192,full_193,full_194,full_195,full_196,full_197,full_198,full_199,full_200,full_201,full_202,full_203,full_204,full_205,full_206,full_207,Bool.and_self]

theorem certified : DataOK := by
  have s := start
  have f := full
  simp only [List.all_eq_true,List.mem_range] at s f
  exact ⟨s,f⟩

end Classification.Decimal.Cell

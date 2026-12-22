import Classification.Cubic.Start0
import Classification.Cubic.Start1
import Classification.Cubic.Start2
import Classification.Cubic.Start3
import Classification.Cubic.Start4
import Classification.Cubic.Start5
import Classification.Cubic.Start6
import Classification.Cubic.Start7
import Classification.Cubic.Full0
import Classification.Cubic.Full1
import Classification.Cubic.Account

namespace Classification.Octal.Cubic

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem start : (List.range 512).all startCheck=true := by
  have e : List.range 512=
    List.range' 0 8 ++
    List.range' 8 8 ++
    List.range' 16 8 ++
    List.range' 24 8 ++
    List.range' 32 8 ++
    List.range' 40 8 ++
    List.range' 48 8 ++
    List.range' 56 8 ++
    List.range' 64 8 ++
    List.range' 72 8 ++
    List.range' 80 8 ++
    List.range' 88 8 ++
    List.range' 96 8 ++
    List.range' 104 8 ++
    List.range' 112 8 ++
    List.range' 120 8 ++
    List.range' 128 8 ++
    List.range' 136 8 ++
    List.range' 144 8 ++
    List.range' 152 8 ++
    List.range' 160 8 ++
    List.range' 168 8 ++
    List.range' 176 8 ++
    List.range' 184 8 ++
    List.range' 192 8 ++
    List.range' 200 8 ++
    List.range' 208 8 ++
    List.range' 216 8 ++
    List.range' 224 8 ++
    List.range' 232 8 ++
    List.range' 240 8 ++
    List.range' 248 8 ++
    List.range' 256 8 ++
    List.range' 264 8 ++
    List.range' 272 8 ++
    List.range' 280 8 ++
    List.range' 288 8 ++
    List.range' 296 8 ++
    List.range' 304 8 ++
    List.range' 312 8 ++
    List.range' 320 8 ++
    List.range' 328 8 ++
    List.range' 336 8 ++
    List.range' 344 8 ++
    List.range' 352 8 ++
    List.range' 360 8 ++
    List.range' 368 8 ++
    List.range' 376 8 ++
    List.range' 384 8 ++
    List.range' 392 8 ++
    List.range' 400 8 ++
    List.range' 408 8 ++
    List.range' 416 8 ++
    List.range' 424 8 ++
    List.range' 432 8 ++
    List.range' 440 8 ++
    List.range' 448 8 ++
    List.range' 456 8 ++
    List.range' 464 8 ++
    List.range' 472 8 ++
    List.range' 480 8 ++
    List.range' 488 8 ++
    List.range' 496 8 ++
    List.range' 504 8 := by decide +kernel
  rw [e]
  simp only [List.all_append,
    start_0,start_1,start_2,start_3,start_4,start_5,start_6,start_7,start_8,start_9,start_10,start_11,start_12,start_13,start_14,start_15,start_16,start_17,start_18,start_19,start_20,start_21,start_22,start_23,start_24,start_25,start_26,start_27,start_28,start_29,start_30,start_31,start_32,start_33,start_34,start_35,start_36,start_37,start_38,start_39,start_40,start_41,start_42,start_43,start_44,start_45,start_46,start_47,start_48,start_49,start_50,start_51,start_52,start_53,start_54,start_55,start_56,start_57,start_58,start_59,start_60,start_61,start_62,start_63,Bool.and_self]

theorem full : (List.range 32).all fullCheck=true := by
  have e : List.range 32=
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
    List.range' 30 2 := by decide +kernel
  rw [e]
  simp only [List.all_append,
    full_0,full_1,full_2,full_3,full_4,full_5,full_6,full_7,full_8,full_9,full_10,full_11,full_12,full_13,full_14,full_15,Bool.and_self]

theorem certified : DataOK := by
  have s := start
  have f := full
  simp only [List.all_eq_true,List.mem_range] at s f
  exact ⟨s,f⟩

end Classification.Octal.Cubic

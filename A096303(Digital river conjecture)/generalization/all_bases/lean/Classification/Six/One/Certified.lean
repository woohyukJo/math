import Classification.Six.One.Start0
import Classification.Six.One.Start1
import Classification.Six.One.Full0
import Classification.Six.One.Full1
import Classification.Six.One.Full2
import Classification.Six.One.Full3
import Classification.Six.One.Account

namespace Classification.Six.One

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem start : (List.range 36).all startCheck=true := by
  have e : List.range 36=
    List.range' 0 3 ++
    List.range' 3 3 ++
    List.range' 6 3 ++
    List.range' 9 3 ++
    List.range' 12 3 ++
    List.range' 15 3 ++
    List.range' 18 3 ++
    List.range' 21 3 ++
    List.range' 24 3 ++
    List.range' 27 3 ++
    List.range' 30 3 ++
    List.range' 33 3 := by decide +kernel
  rw [e]
  simp only [List.all_append,
    start_0,start_3,start_6,start_9,start_12,start_15,start_18,start_21,start_24,start_27,start_30,start_33,Bool.and_self]

theorem full : (List.range 1296).all fullCheck=true := by
  have e : List.range 1296=
    List.range' 0 36 ++
    List.range' 36 36 ++
    List.range' 72 36 ++
    List.range' 108 36 ++
    List.range' 144 36 ++
    List.range' 180 36 ++
    List.range' 216 36 ++
    List.range' 252 36 ++
    List.range' 288 36 ++
    List.range' 324 36 ++
    List.range' 360 36 ++
    List.range' 396 36 ++
    List.range' 432 36 ++
    List.range' 468 36 ++
    List.range' 504 36 ++
    List.range' 540 36 ++
    List.range' 576 36 ++
    List.range' 612 36 ++
    List.range' 648 36 ++
    List.range' 684 36 ++
    List.range' 720 36 ++
    List.range' 756 36 ++
    List.range' 792 36 ++
    List.range' 828 36 ++
    List.range' 864 36 ++
    List.range' 900 36 ++
    List.range' 936 36 ++
    List.range' 972 36 ++
    List.range' 1008 36 ++
    List.range' 1044 36 ++
    List.range' 1080 36 ++
    List.range' 1116 36 ++
    List.range' 1152 36 ++
    List.range' 1188 36 ++
    List.range' 1224 36 ++
    List.range' 1260 36 := by decide +kernel
  rw [e]
  simp only [List.all_append,
    full_0,full_36,full_72,full_108,full_144,full_180,full_216,full_252,full_288,full_324,full_360,full_396,full_432,full_468,full_504,full_540,full_576,full_612,full_648,full_684,full_720,full_756,full_792,full_828,full_864,full_900,full_936,full_972,full_1008,full_1044,full_1080,full_1116,full_1152,full_1188,full_1224,full_1260,Bool.and_self]

theorem certified : DataOK := by
  have s := start
  have f := full
  simp only [List.all_eq_true,List.mem_range] at s f
  exact ⟨s,f⟩

end Classification.Six.One

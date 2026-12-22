import Classification.Six.Cell.Start0
import Classification.Six.Cell.Full0
import Classification.Six.Cell.Full1
import Classification.Six.Cell.Full2
import Classification.Six.Cell.Account

namespace Classification.Six.Cell

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem start : (List.range 36).all startCheck=true := by
  have e : List.range 36=
    List.range' 0 6 ++
    List.range' 6 6 ++
    List.range' 12 6 ++
    List.range' 18 6 ++
    List.range' 24 6 ++
    List.range' 30 6 := by decide +kernel
  rw [e]
  simp only [List.all_append,
    start_0,start_6,start_12,start_18,start_24,start_30,Bool.and_self]

theorem full : (List.range 162).all fullCheck=true := by
  have e : List.range 162=
    List.range' 0 6 ++
    List.range' 6 6 ++
    List.range' 12 6 ++
    List.range' 18 6 ++
    List.range' 24 6 ++
    List.range' 30 6 ++
    List.range' 36 6 ++
    List.range' 42 6 ++
    List.range' 48 6 ++
    List.range' 54 6 ++
    List.range' 60 6 ++
    List.range' 66 6 ++
    List.range' 72 6 ++
    List.range' 78 6 ++
    List.range' 84 6 ++
    List.range' 90 6 ++
    List.range' 96 6 ++
    List.range' 102 6 ++
    List.range' 108 6 ++
    List.range' 114 6 ++
    List.range' 120 6 ++
    List.range' 126 6 ++
    List.range' 132 6 ++
    List.range' 138 6 ++
    List.range' 144 6 ++
    List.range' 150 6 ++
    List.range' 156 6 := by decide +kernel
  rw [e]
  simp only [List.all_append,
    full_0,full_6,full_12,full_18,full_24,full_30,full_36,full_42,full_48,full_54,full_60,full_66,full_72,full_78,full_84,full_90,full_96,full_102,full_108,full_114,full_120,full_126,full_132,full_138,full_144,full_150,full_156,Bool.and_self]

theorem certified : DataOK := by
  have s := start
  have f := full
  simp only [List.all_eq_true,List.mem_range] at s f
  exact ⟨s,f⟩

end Classification.Six.Cell

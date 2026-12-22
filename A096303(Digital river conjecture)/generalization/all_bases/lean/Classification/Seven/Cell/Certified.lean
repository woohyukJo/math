import Classification.Seven.Cell.Start0
import Classification.Seven.Cell.Start1
import Classification.Seven.Cell.Full0
import Classification.Seven.Cell.Full1
import Classification.Seven.Cell.Full2
import Classification.Seven.Cell.Account

namespace Classification.Seven.Cell

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem start : (List.range 49).all startCheck=true := by
  have e : List.range 49=
    List.range' 0 7 ++
    List.range' 7 7 ++
    List.range' 14 7 ++
    List.range' 21 7 ++
    List.range' 28 7 ++
    List.range' 35 7 ++
    List.range' 42 7 := by decide +kernel
  rw [e]
  simp only [List.all_append,
    start_0,start_7,start_14,start_21,start_28,start_35,start_42,Bool.and_self]

theorem full : (List.range 133).all fullCheck=true := by
  have e : List.range 133=
    List.range' 0 7 ++
    List.range' 7 7 ++
    List.range' 14 7 ++
    List.range' 21 7 ++
    List.range' 28 7 ++
    List.range' 35 7 ++
    List.range' 42 7 ++
    List.range' 49 7 ++
    List.range' 56 7 ++
    List.range' 63 7 ++
    List.range' 70 7 ++
    List.range' 77 7 ++
    List.range' 84 7 ++
    List.range' 91 7 ++
    List.range' 98 7 ++
    List.range' 105 7 ++
    List.range' 112 7 ++
    List.range' 119 7 ++
    List.range' 126 7 := by decide +kernel
  rw [e]
  simp only [List.all_append,
    full_0,full_7,full_14,full_21,full_28,full_35,full_42,full_49,full_56,full_63,full_70,full_77,full_84,full_91,full_98,full_105,full_112,full_119,full_126,Bool.and_self]

theorem certified : DataOK := by
  have s := start
  have f := full
  simp only [List.all_eq_true,List.mem_range] at s f
  exact ⟨s,f⟩

end Classification.Seven.Cell

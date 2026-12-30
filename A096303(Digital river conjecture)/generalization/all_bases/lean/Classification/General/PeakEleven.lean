import Classification.General.PeakCheck

/-! Base eleven, negative cycle 2,4,8,6 modulo ten. The row's floor
is one, so its four reference words use coefficient zero. -/
namespace Classification.General.PeakWord

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 50000 in
theorem eleven_results :
    result 11 0 2 = 56 ∧ result 11 0 4 = 60 ∧
    result 11 0 8 = 58 ∧ result 11 0 16 = 54 := by decide +kernel

end Classification.General.PeakWord

import ZeroCycle.Short.Walk
namespace ZeroCycle.Short
set_option maxRecDepth 30000
set_option maxHeartbeats 90000000
theorem f15 : fcheck 15=true := by decide +kernel
theorem r15 : rcheck 15=true := by decide +kernel
theorem f11 : fcheck 11=true := by decide +kernel
theorem r11 : rcheck 11=true := by decide +kernel
theorem f7 : fcheck 7=true := by decide +kernel
theorem r7 : rcheck 7=true := by decide +kernel
end ZeroCycle.Short

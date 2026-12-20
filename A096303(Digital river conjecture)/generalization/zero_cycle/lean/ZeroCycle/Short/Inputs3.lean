import ZeroCycle.Short.Walk
namespace ZeroCycle.Short
set_option maxRecDepth 30000
set_option maxHeartbeats 90000000
theorem f12 : fcheck 12=true := by decide +kernel
theorem r12 : rcheck 12=true := by decide +kernel
theorem f8 : fcheck 8=true := by decide +kernel
theorem r8 : rcheck 8=true := by decide +kernel
end ZeroCycle.Short

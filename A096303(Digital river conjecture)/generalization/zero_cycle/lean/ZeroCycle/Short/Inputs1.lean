import ZeroCycle.Short.Walk
namespace ZeroCycle.Short
set_option maxRecDepth 30000
set_option maxHeartbeats 90000000
theorem f14 : fcheck 14=true := by decide +kernel
theorem r14 : rcheck 14=true := by decide +kernel
theorem f10 : fcheck 10=true := by decide +kernel
theorem r10 : rcheck 10=true := by decide +kernel
theorem f6 : fcheck 6=true := by decide +kernel
theorem r6 : rcheck 6=true := by decide +kernel
end ZeroCycle.Short

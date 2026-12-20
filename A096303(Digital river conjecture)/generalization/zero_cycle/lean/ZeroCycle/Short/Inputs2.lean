import ZeroCycle.Short.Walk
namespace ZeroCycle.Short
set_option maxRecDepth 30000
set_option maxHeartbeats 90000000
theorem f13 : fcheck 13=true := by decide +kernel
theorem r13 : rcheck 13=true := by decide +kernel
theorem f9 : fcheck 9=true := by decide +kernel
theorem r9 : rcheck 9=true := by decide +kernel
theorem f5 : fcheck 5=true := by decide +kernel
theorem r5 : rcheck 5=true := by decide +kernel
end ZeroCycle.Short

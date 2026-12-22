import Classification.Six.Signed.Seed.Code

namespace Classification.Six.Signed.Seed
set_option Elab.async false

set_option maxRecDepth 32768 in
set_option maxHeartbeats 25000000 in
theorem firstStage : scan 1082 1296 starts=[1951] := by decide +kernel

theorem lastStage : scan 214 214 [1951]=[1999] := by decide +kernel

end Classification.Six.Signed.Seed

import Classification.Decimal.PairCycle.Sync.SeedRows

namespace Classification.Decimal.PairCycle.Sync
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

theorem at10930 : run 14 10944 row10944=row10930 := by decide +kernel

theorem at10900 : run 30 10930 row10930=row10900 := by decide +kernel

end Classification.Decimal.PairCycle.Sync

import Classification.General.SeedLong
import Classification.General.SeedInputs

namespace Classification.Native.Seed

theorem long127 : General.SeedEval.Long.passed = true := by native_decide

theorem suffixes : General.SeedEval.roster.all General.SeedEval.Long.tail = true := by
  native_decide

end Classification.Native.Seed

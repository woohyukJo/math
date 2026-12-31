import Classification.General.ExitInputs

namespace Classification.Native.Exit

open General.ExitEval

theorem ok1 : part1.all test = true := by native_decide

end Classification.Native.Exit

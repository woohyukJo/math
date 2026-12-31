import Classification.General.ExitInputs

namespace Classification.Native.Exit

open General.ExitEval

theorem ok5 : part5.all test = true := by native_decide

end Classification.Native.Exit

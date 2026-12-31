import Classification.General.ExitInputs

namespace Classification.Native.Exit

open General.ExitEval

theorem ok3 : part3.all test = true := by native_decide

end Classification.Native.Exit

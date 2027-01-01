import Classification.General.RecoverInputs

namespace Classification.Native.Recover

open General.RecoverEval

theorem ok13 : part13.all checked = true := by native_decide

end Classification.Native.Recover

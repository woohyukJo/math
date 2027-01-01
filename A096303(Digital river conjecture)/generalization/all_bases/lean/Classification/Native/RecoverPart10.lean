import Classification.General.RecoverInputs

namespace Classification.Native.Recover

open General.RecoverEval

theorem ok10 : part10.all checked = true := by native_decide

end Classification.Native.Recover

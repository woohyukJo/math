import Classification.General.RecoverInputs

namespace Classification.Native.Recover

open General.RecoverEval

theorem ok08 : part08.all checked = true := by native_decide

end Classification.Native.Recover

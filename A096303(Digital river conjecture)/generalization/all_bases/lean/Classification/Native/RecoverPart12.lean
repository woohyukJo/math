import Classification.General.RecoverInputs

namespace Classification.Native.Recover

open General.RecoverEval

theorem ok12 : part12.all checked = true := by native_decide

end Classification.Native.Recover

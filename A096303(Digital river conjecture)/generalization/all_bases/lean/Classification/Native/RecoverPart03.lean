import Classification.General.RecoverInputs

namespace Classification.Native.Recover

open General.RecoverEval

theorem ok03 : part03.all checked = true := by native_decide

end Classification.Native.Recover

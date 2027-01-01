import Classification.General.ExitInputs
import Classification.General.WordFast

namespace Classification.Native.Word
open General

theorem ok7 : ExitEval.part7.all LowerWord.Fast.check = true := by native_decide

end Classification.Native.Word

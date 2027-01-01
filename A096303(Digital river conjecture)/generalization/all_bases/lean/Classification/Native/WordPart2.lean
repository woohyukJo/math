import Classification.General.ExitInputs
import Classification.General.WordFast

namespace Classification.Native.Word
open General

theorem ok2 : ExitEval.part2.all LowerWord.Fast.check = true := by native_decide

end Classification.Native.Word

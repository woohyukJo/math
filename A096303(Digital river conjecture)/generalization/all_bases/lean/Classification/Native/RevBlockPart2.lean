import Classification.General.RevBlockInputs

namespace Classification.Native.RevBlock

open General.RevBlock.Eval

theorem ok2 : part2.all validate = true := by native_decide

end Classification.Native.RevBlock

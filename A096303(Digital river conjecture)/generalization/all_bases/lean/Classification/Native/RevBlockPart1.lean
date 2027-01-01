import Classification.General.RevBlockInputs

namespace Classification.Native.RevBlock

open General.RevBlock.Eval

theorem ok1 : part1.all validate = true := by native_decide

end Classification.Native.RevBlock

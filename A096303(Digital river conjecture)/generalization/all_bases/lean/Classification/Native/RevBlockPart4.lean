import Classification.General.RevBlockInputs

namespace Classification.Native.RevBlock

open General.RevBlock.Eval

theorem ok4 : part4.all validate = true := by native_decide

end Classification.Native.RevBlock

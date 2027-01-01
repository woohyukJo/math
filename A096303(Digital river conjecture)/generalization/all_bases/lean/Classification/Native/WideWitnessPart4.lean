import Classification.General.WideWitnessInputs

namespace Classification.Native.WideWitness

open General.WideWitness

theorem ok4 : part4.all test = true := by native_decide

end Classification.Native.WideWitness

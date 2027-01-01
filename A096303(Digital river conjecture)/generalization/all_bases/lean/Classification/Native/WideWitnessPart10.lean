import Classification.General.WideWitnessInputs

namespace Classification.Native.WideWitness

open General.WideWitness

theorem ok10 : part10.all test = true := by native_decide

end Classification.Native.WideWitness

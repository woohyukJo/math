import Classification.General.WideWitnessInputs

namespace Classification.Native.WideWitness

open General.WideWitness

theorem ok1 : part1.all test = true := by native_decide

end Classification.Native.WideWitness

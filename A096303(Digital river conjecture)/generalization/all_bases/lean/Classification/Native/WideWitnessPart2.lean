import Classification.General.WideWitnessInputs

namespace Classification.Native.WideWitness

open General.WideWitness

theorem ok2 : part2.all test = true := by native_decide

end Classification.Native.WideWitness

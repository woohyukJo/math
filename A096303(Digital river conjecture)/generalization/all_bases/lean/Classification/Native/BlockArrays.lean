import Classification.General.BlockCover

/- Read the small tables back against the digit recursion, residue
formula and rational prices, independently of the shortest paths. -/
namespace Classification.Native.Block

open General.Block.Jobs

theorem arrays_checked : arraysOK = true := by native_decide

end Classification.Native.Block

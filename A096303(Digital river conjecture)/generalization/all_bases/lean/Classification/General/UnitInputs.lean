import Classification.General.UnitEval

/-! The coefficient a is the one tested below the local floor.
Every choice of ref is verified by UnitEval.reference. -/
namespace Classification.General.UnitEval

def part0 : List Job := [
  ⟨108,1,106,0,0,-8⟩]

def part1 : List Job := [
  ⟨108,1,106,1,0,-8⟩]

def part2 : List Job := [
  ⟨43,14,2,0,-4,-5⟩,
  ⟨46,15,2,1,-4,-6⟩,
  ⟨47,2,11,0,-1,-4⟩,
  ⟨51,10,4,0,-2,-5⟩,
  ⟨55,18,2,0,-5,-6⟩,
  ⟨63,10,5,0,-5,-6⟩,
  ⟨64,27,3,0,-3,-7⟩,
  ⟨67,10,10,0,-3,-7⟩,
  ⟨69,12,8,0,-4,-5⟩,
  ⟨72,1,35,0,-1,-6⟩,
  ⟨74,13,9,0,-4,-6⟩,
  ⟨76,7,20,1,-2,-9⟩,
  ⟨76,7,20,3,-2,-9⟩,
  ⟨77,4,18,0,-2,-5⟩,
  ⟨79,14,12,0,-2,-9⟩,
  ⟨80,3,39,0,-2,-6⟩,
  ⟨82,3,18,0,-2,-10⟩,
  ⟨85,4,6,0,-3,-10⟩,
  ⟨87,14,14,0,-4,-7⟩,
  ⟨90,3,11,0,-4,-8⟩,
  ⟨90,9,11,0,-2,-8⟩,
  ⟨90,33,11,0,-2,-8⟩,
  ⟨91,14,12,0,-2,-11⟩,
  ⟨97,32,2,0,-9,-11⟩,
  ⟨103,2,8,0,-4,-11⟩,
  ⟨103,38,8,0,-2,-11⟩,
  ⟨127,2,6,0,-3,-14⟩]

def jobs := part0 ++ (part1 ++ part2)

end Classification.General.UnitEval

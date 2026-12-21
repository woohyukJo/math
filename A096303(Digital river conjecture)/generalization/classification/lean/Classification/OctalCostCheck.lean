import Classification.OctalCostData
namespace Classification.Octal.Cost

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem baseChecks : seed 1 0=0 ∧ seed 2 0=0 ∧ seed 1 511=371441 ∧ seed 2 511=407048 ∧
    checkSeed 1=true ∧ checkSeed 2=true ∧
    (List.range 5).all (fun j => checkLoss 1 (j+3) && checkLoss 2 (j+3))=true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 15000000 in
theorem allFirst : (List.range 512).all (jumpsAt 1)=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 15000000 in
theorem allSecond : (List.range 512).all (jumpsAt 2)=true := by decide +kernel

end Classification.Octal.Cost

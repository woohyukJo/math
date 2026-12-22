import Classification.Lag.Trail
import Classification.Lag.Charge

namespace Classification.Octal.Lag
open Envelope

instance (X T H Y Z : Nat) : Decidable (Pay X T H Y Z) := by unfold Pay;infer_instance

abbrev Jumps := List (Nat × Nat × Nat × Nat)

def jumps (F G : Nat) : Nat → Nat → Nat → Jumps → Bool
  | X,T,H,[] => (X==F) && (T==G) && decide (H<4096)
  | X,T,H,(Y,U,Z,W)::rest =>
      decide (X<Y) && decide (Y<4096) && decide (T≤Z) && decide (Z≤U) &&
      decide (U<32768) && decide (H<4096) && decide (Pay X T H Y Z) &&
      trail Y W (U-Z) Z 64 && jumps F G Y U W rest

def path5 : Jumps := [
  (61,11,8,3831),
  (64,32,12,3702),
  (65,66,32,3481),
  (72,138,97,3644),
  (73,154,138,3675),
  (75,195,165,3712),
  (80,272,213,3702),
  (88,442,337,3893),
  (128,656,615,3702),
  (136,826,721,3893),
  (144,1031,912,3649),
  (192,1546,1243,3644),
  (427,3584,3540,2551)]

def path6 : Jumps := [
  (453,11,8,3831),
  (512,144,82,3702),
  (520,314,209,3893),
  (528,519,400,3649),
  (576,1034,731,3644),
  (577,1050,1034,3675),
  (579,1091,1061,3712),
  (584,1168,1109,3702),
  (592,1338,1233,3893),
  (640,2064,1671,3702),
  (704,3130,2644,3893),
  (1024,5136,4784,3702),
  (1088,6202,5716,3893),
  (1152,8199,6936,3649),
  (1536,12298,9917,3644),
  (3456,28672,28499,64)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem pathFive : jumps 427 3584 56 0 64 path5=true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem pathSix : jumps 3456 28672 448 0 64 path6=true := by decide +kernel

end Classification.Octal.Lag

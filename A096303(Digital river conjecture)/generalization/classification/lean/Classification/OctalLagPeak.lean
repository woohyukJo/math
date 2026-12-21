import Classification.OctalHighGap

namespace Classification.Octal.Grid
open Envelope

def lagRoute : Rows := [
  (512,16,9),(520,64,24),(576,128,80),(621,176,174),(624,184,177),
  (640,200,193),(648,256,208),(693,304,302),(696,312,305),(704,512,320),
  (1024,1024,640),(1224,1232,1225),(1280,1344,1288),(1344,1536,1408),
  (1536,2048,1600),(1600,2560,2112),(1664,3072,2624),(1728,3584,3136)]

theorem lagVerified : certify 448 0 1728 3584 lagRoute=true := by decide +kernel

/-- From 7R at coefficient three, the height stays below 28R
    through the following seven words of length R. -/
theorem lagPeak {m : Nat} (hm : 70≤m) :
    Delay 2 3 0 (7*8^m) (28*8^m) (7*8^m) := by
  intro i j x y time low tag path
  let k := m-6
  have hk : 64≤k := by unfold k;omega
  have scale : 8^m=64*8^(k+4) := by
    rw [show (64:Nat)=8^2 by decide,← Nat.pow_add,show 2+(k+4)=m by unfold k;omega]
  have start : x≤space k 448+slack k := by unfold space;omega
  have tx : Grid.time k 3584=7*8^m := by
    rw [scale,show 8^(k+4)=8*8^(k+3) from Nat.pow_succ']
    unfold Grid.time;omega
  have b := (follow (a:=2) (.inr rfl) hk tag (origin start) lagVerified).2 path (by rw [tx];exact time)
  have small : slack k<8^(k+4) := O.powStrict (by omega : k-9<k+4)
  unfold space at b;omega

end Classification.Octal.Grid

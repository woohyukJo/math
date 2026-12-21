import Classification.OctalAfterR

namespace Classification.Octal.Grid
open Envelope

def extraRoute : Rows := [
  (512,16,9),(520,64,24),(576,128,80),(698,256,251),(712,272,265),
  (768,384,328),(776,448,392),(784,512,456),(1024,640,584),
  (1088,1024,704),(1536,1536,1152),(2120,2128,2121),(2176,2240,2184),
  (3072,3584,3136),(3439,4097,4097)]

theorem extraVerified : certify 448 0 3439 4097 extraRoute=true := by decide +kernel

theorem shortEntry (ha : a=1 ∨ a=2) (hh : 72≤h) :
    Delay a (a+1) 0 (7*8^(h-2)+8^(h-17)) (7*8^(h-1)) (8^(h-1)+8^(h-5)) := by
  intro i j x y time low tag path
  let k := h-8
  have hk : 64≤k := by unfold k;omega
  have sx : space k 448=7*8^(h-2) := by
    change (7*8^2)*8^(k+4)=_
    rw [Nat.mul_assoc,← Nat.pow_add,show 2+(k+4)=h-2 by unfold k;omega]
  have tx : Grid.time k 4097=8^(h-1)+8^(h-5) := by
    change (8^4+1)*8^(k+3)=_
    rw [Nat.succ_mul (8^4),← Nat.pow_add,show 4+(k+3)=h-1 by unfold k;omega,
      show k+3=h-5 by unfold k;omega]
  have eq : slack k=8^(h-17) := by rw [slack,show k-9=h-17 by unfold k;omega]
  have start : x≤space k 448+slack k := by rw [sx,eq];exact low
  have b := (follow ha hk tag (origin start) extraVerified).2 path (by rw [tx];exact time)
  have small : slack k<8^(k+4) := O.powStrict (by omega : k-9<k+4)
  have e : 7*8^(h-1)=3584*8^(k+4) := by
    rw [show h-1=3+(k+4) by unfold k;omega,Nat.pow_add 8 3]
    omega
  have : 0<8^(k+4) := O.pow_pos _
  unfold space at b;omega

end Classification.Octal.Grid

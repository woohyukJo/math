import Classification.Six.Grid.Move

namespace Classification.Six.Grid

def route : Rows :=
  [(156,162,157),(186,216,192),(216,252,222),(432,648,475),
   (468,864,690),(504,1080,906),(540,1296,1122),(1262,1729,1729)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem valid : verify 0 0 1262 1729 route=true := by decide +kernel

theorem limit {k i x : Nat} (hk : 80≤k) (small : x≤pad k)
    (tag : Tagged 2 3 0 i x) : At k i x 1262 1729 :=
  follow hk tag (initial (by rw [space,Nat.zero_mul,Nat.zero_add];exact small)) valid

/-- The coefficient-three comparison in either phase of label two
    cannot hit P on an input clock at most 2P/9. -/
theorem window {h i x j y : Nat} (hh : 88≤h)
    (small : x≤6^(h-18)) (timeBound : 9*j≤2*6^h+9)
    (tag : Tagged 2 3 0 i x) (p : Track 3 0 i x j y) : y<6^h := by
  let k := h-8
  have hk : 80≤k := by unfold k;omega
  have sx : x≤pad k := by unfold pad k;rw [Nat.sub_sub];exact small
  have high : 6^h=7776*6^(k+3) := by
    change _=6^5*_
    rw [← Nat.pow_add,show 5+(k+3)=h by unfold k;omega]
  have pos : 0<6^(k+3) := R.pow_pos _
  have t : j≤time k 1729 := by unfold time;omega
  have b := (limit hk sx tag).2 p t
  have slackBound : pad k≤6^(k+3) := R.pow_mono (by omega : k-10≤k+3)
  rw [space,show k+4=(k+3)+1 by omega,Nat.pow_succ'] at b
  omega

end Classification.Six.Grid

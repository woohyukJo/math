import Classification.Seven.Grid.Move

namespace Classification.Seven.Grid

def route : Rows :=
  [(343,98,78),(392,196,154),(441,343,260),(686,686,520),
   (742,749,744),(749,763,757),(756,784,772),(784,833,805),
   (833,931,889),(840,980,940),(1029,1372,1131),(1078,1470,1428),
   (1127,1715,1534),(1183,1778,1773),(1246,1862,1849),(1274,1911,1883),
   (1323,2009,1967),(1372,2401,2064),(1813,2744,2709),(2401,4802,3096),
   (2450,4900,4858),(2499,5145,4964),(2555,5208,5203),(2618,5292,5279),
   (2646,5341,5313),(2695,5439,5397),(2744,7203,5494),(2793,7301,7259),
   (2842,7546,7365),(2898,7609,7604),(2961,7693,7680),(2989,7742,7714),
   (3038,7840,7798),(3087,9604,7895),(3136,9702,9660),(3185,9947,9766),
   (3241,10010,10005),(3304,10094,10081),(3332,10143,10115),(3381,10241,10199),
   (3430,12005,10296),(3479,12103,12061),(3528,12348,12167),(3584,12411,12406),
   (3647,12495,12482),(3675,12544,12516),(3724,12642,12600),(3773,14406,12697),
   (4116,15092,14802),(4459,16807,15541),(4900,17150,17060),(5145,17493,17327),
   (5537,17934,17899),(5586,18032,17990),(5635,18179,18096),(5831,18522,18326),
   (6174,19208,18918),(7203,19894,19757),(7546,20580,20290),(7889,21609,21029),
   (9604,24010,22854),(12348,27097,26853),(12691,27783,27493),(13034,28812,28232),
   (14406,31213,29847),(16230,33622,33622)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem valid : verify 196 0 16230 33622 route=true := by decide +kernel

theorem limit {k i x : Nat} (hk : 80≤k) (small : x≤space k 196+pad k)
    (tag : Tagged 3 0 i x) : At k i x 16230 33622 :=
  follow hk tag (initial small) valid

/-- At coefficient three the first hit of P must follow the input
    clock 2P/7 + P/7^5 for either nonzero phase. -/
theorem window {h i x j y : Nat} (hh : 89≤h)
    (small : x≤4*7^(h-3)+7^(h-19))
    (bound : j≤2*7^(h-1)+7^(h-5)+1)
    (tag : Tagged 3 0 i x) (p : Track 3 0 i x j y) : y<7^h := by
  let k := h-9
  have hk : 80≤k := by unfold k;omega
  have high : 7^h=117649*7^(k+3) := by
    change _=7^6*_
    rw [← Nat.pow_add,show 6+(k+3)=h by unfold k;omega]
  have pos : 0<7^(k+3) := R.pow_pos _
  have lo : x≤space k 196+pad k := by
    unfold space pad
    rw [show h-3=2+(k+4) by unfold k;omega, Nat.pow_add 7 2,
      show h-19=k-10 by unfold k;omega] at small
    omega
  have cut : j≤time k 33622 := by
    rw [show h-1=5+(k+3) by unfold k;omega, Nat.pow_add 7 5,
      show h-5=(k+3)+1 by unfold k;omega,Nat.pow_succ'] at bound
    unfold time;omega
  have b := (limit hk lo tag).2 p cut
  have slackBound : pad k≤7^(k+3) := R.pow_mono (by omega : k-10≤k+3)
  rw [space,show k+4=(k+3)+1 by omega,Nat.pow_succ'] at b
  omega

end Classification.Seven.Grid

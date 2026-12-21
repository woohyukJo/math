import Classification.Decimal.Grid.Mixed
namespace Classification.Decimal.Grid
open Envelope

def three : Rows := [(1000,2000,1237),(2000,10000,3431),(10000,100000,20179)]
def four : Rows := [
  (20,30,22),(27,100,0),(100,200,161),(180,1000,0),
  (400,1220,1212),(408,1300,0),(700,1700,1626),(730,2000,0),
  (1000,3000,2122),(1100,4000,3143),(1200,5000,4143),(1300,6000,5143),
  (1400,7000,6143),(1500,8000,7143),(1600,9000,8143),(1700,10000,9143),
  (2001,10120,10116),(2009,10200,0),(2015,10210,10207),(2020,10220,10213),
  (2028,10300,0),(2063,10340,10336),(2070,10350,10344),(2090,10380,10372),
  (2092,10400,0),(2100,11000,10402),(2190,11100,11093),(2220,11130,11123),
  (2240,11160,11152),(2244,11200,0),(2300,11300,11230),(2500,11600,11526),
  (2540,12000,0),(3000,13000,12237),(3700,20000,0),(4010,20120,20113),
  (4030,20150,20142),(4035,20200,0),(4100,20300,20239),(4120,20330,20322),
  (4127,20400,0),(4200,20500,20461),(4250,21000,0),(5000,22000,21433),
  (5900,23000,22932),(6200,23300,23235),(6400,23600,23526),(6440,24000,0),
  (7000,25000,24300),(9000,28000,27267),(9200,30000,0),(10000,100000,30219)]
def five : Rows := [
  (100,20,13),(108,100,0),(200,200,175),(290,300,293),
  (320,330,323),(327,400,0),(400,500,450),(450,1000,0),
  (602,1080,1074),(604,1100,0),(1000,2000,1303),(1800,10000,0),
  (2000,10100,10050),(2090,10200,10193),(2120,10230,10223),(2127,10300,0),
  (2200,10400,10350),(2260,11000,0),(3000,12000,11423),(5100,14200,14130),
  (5180,15000,0),(6000,16000,15685),(6400,20000,0),(6404,20001,20001)]

theorem threeOK : verify 3 0 0 10000 100000 three=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem fourOK : test 4 0 0 10000 100000 four=true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem fiveOK : test 5 61 0 6404 20001 five=true := by decide +kernel

theorem unitThree {k : Nat} (hk : 80≤k) : UnitWord 3 k := by
  apply unitOfRoute
  intro i x small tag
  have a : At 3 k i x 0 0 := initial (by rw [space,Nat.zero_mul,Nat.zero_add];exact small)
  exact follow hk (by decide) tag a threeOK

theorem unitFour {k : Nat} (hk : 84≤k) : UnitWord 4 k := by
  apply unitOfRoute
  intro i x small tag
  have a : At 4 k i x 0 0 := initial (by rw [space,Nat.zero_mul,Nat.zero_add];exact small)
  exact walk hk (by decide) tag a (unitThree (by omega)) fourOK

theorem limitFive {k i x : Nat} (hk : 88≤k) (small : x≤space k 61+pad k 5) (tag : Tagged 5 0 i x) :
    At 5 k i x 6404 20001 :=
  walk (by omega) (by decide) tag (initial small) (unitFour (by omega)) fiveOK

end Classification.Decimal.Grid

import Classification.Decimal.PairCycle.Sync.SeedRows

namespace Classification.Decimal.PairCycle.Sync
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

def row10372 : List Nat := [
  10098,11313,13014,14553,14697,15021,5364,6012,6264,7011,7164,8001,8064,9000,10098,11313,
  13014,14553,14697,15021,15264,16011,16164,17001,17064,18000]

def row10244 : List Nat := [
  10411,12112,14038,15019,5227,6001,6127,7009,7027,7999,9106,10411,12112,14038,15019,15127,
  16009,16027,16999,18106]

def row10116 : List Nat := [
  11309,13307,14999,5099,5999,7043,8195,9662,11309,13307,14999,16043,17195,18662]

def row9872 : List Nat := [
  11857,14350,14980,14899,5818,7717,9688,11857,14350,14980,16717,18688]

def row9744 : List Nat := [
  11531,13997,14996,14987,6437,8831,11531,13997,14996,15437,17831]

def row9616 : List Nat := [
  10989,14013,15003,5157,8271,10989,14013,15003,17271]

def row9488 : List Nat := [
  10933,13993,15001,7729,10933,13993,15001,16729]

def row9360 : List Nat := [
  11012,14000,14990,6998,11012,14000,14990,15998]

def row9232 : List Nat := [
  11001,14007,15015,6834,11001,14007,15015,15834]

def row9104 : List Nat := [
  10999,14050,15004,6607,10999,14050,15004,15607]

def row8976 : List Nat := [
  10871,13976,14939,5912,10871,13976,14939,14984]

def row8848 : List Nat := [
  10329,14001,14991,14910,10329,14001,14991]

def row8720 : List Nat := [
  9841,14008,14989,9841,14008,14989]

def row8592 : List Nat := [
  9461,13997,14996,9461,13997,14996]

theorem at10372 : run 128 10500 row10500=row10372 := by decide +kernel

theorem at10244 : run 128 10372 row10372=row10244 := by decide +kernel

theorem at10116 : run 128 10244 row10244=row10116 := by decide +kernel

theorem at10000 : run 116 10116 row10116=row10000 := by decide +kernel

theorem at9872 : run 128 10000 row10000=row9872 := by decide +kernel

theorem at9744 : run 128 9872 row9872=row9744 := by decide +kernel

theorem at9616 : run 128 9744 row9744=row9616 := by decide +kernel

theorem at9488 : run 128 9616 row9616=row9488 := by decide +kernel

theorem at9360 : run 128 9488 row9488=row9360 := by decide +kernel

theorem at9232 : run 128 9360 row9360=row9232 := by decide +kernel

theorem at9104 : run 128 9232 row9232=row9104 := by decide +kernel

theorem at8976 : run 128 9104 row9104=row8976 := by decide +kernel

theorem at8848 : run 128 8976 row8976=row8848 := by decide +kernel

theorem at8720 : run 128 8848 row8848=row8720 := by decide +kernel

theorem at8592 : run 128 8720 row8720=row8592 := by decide +kernel

theorem at8500 : run 92 8592 row8592=row8500 := by decide +kernel

end Classification.Decimal.PairCycle.Sync

import Classification.Decimal.PairCycle.Sync.SeedRows

namespace Classification.Decimal.PairCycle.Sync
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

def row8372 : List Nat := [
  8899,14011,14992,8899,14011,14992]

def row8244 : List Nat := [
  8987,14009,14999,8987,14009,14999]

def row8116 : List Nat := [
  9012,14043,14988,9012,14043,14988]

def row7988 : List Nat := [
  8911,14221,15004,8911,14221,15004]

def row7860 : List Nat := [
  8099,14012,15011,8099,14012,15011]

def row7732 : List Nat := [
  7701,14001,14991,7701,14001,14991]

def row7604 : List Nat := [
  7087,13999,14998,7087,13999,14998]

def row7476 : List Nat := [
  6671,13997,14996,6671,13997,14996]

def row7348 : List Nat := [
  6129,14013,15003,6129,14013,15003]

def row7220 : List Nat := [
  5920,14038,15010,5920,14038,15010]

def row7092 : List Nat := [
  5990,14306,14990,5990,14306,14990]

def row6964 : List Nat := [
  5628,14898,14997,5628,14898,14997]

theorem at8372 : run 128 8500 row8500=row8372 := by decide +kernel

theorem at8244 : run 128 8372 row8372=row8244 := by decide +kernel

theorem at8116 : run 128 8244 row8244=row8116 := by decide +kernel

theorem at7988 : run 128 8116 row8116=row7988 := by decide +kernel

theorem at7860 : run 128 7988 row7988=row7860 := by decide +kernel

theorem at7732 : run 128 7860 row7860=row7732 := by decide +kernel

theorem at7604 : run 128 7732 row7732=row7604 := by decide +kernel

theorem at7476 : run 128 7604 row7604=row7476 := by decide +kernel

theorem at7348 : run 128 7476 row7476=row7348 := by decide +kernel

theorem at7220 : run 128 7348 row7348=row7220 := by decide +kernel

theorem at7092 : run 128 7220 row7220=row7092 := by decide +kernel

theorem at6964 : run 128 7092 row7092=row6964 := by decide +kernel

theorem at6849 : run 115 6964 row6964=[14993] := by decide +kernel

end Classification.Decimal.PairCycle.Sync

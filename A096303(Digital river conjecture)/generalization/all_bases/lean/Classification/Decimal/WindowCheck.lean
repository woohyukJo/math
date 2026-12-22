import Classification.Decimal.Word

namespace Classification.Decimal.Window

set_option Elab.async false

/-- Each handoff list contains all states surviving from the previous
    checkpoint. The three short stages leave six trajectories. -/
def at32 : List Nat :=
  [10017,10023,10038,10045,10048,10066,10071,10074,10078,10087,10098,
   10099,10107,10110,10111,10114,10122,10123,10125,10129,10135,10146,
   10156,10161,10164,10168,10206,10210,10213,10218,10219,10221,10225]

def at256 : List Nat :=
  [10304,10332,10400,10416,10424,10590,10631,10802,10977,10997,11001,
   11007,11010,11012,11016,11102,11103,11105,11108]

def at1000 : List Nat :=
  [10961,10965,10967,10971,10982,10986]

def at5000 : List Nat :=
  [14961,14965,14967,14971,14982,14986]

def batch : Bool :=
  ((List.range' 9675 370).all fun x => x%3==0 || run (arrives 32 at32) 32 0 x) &&
  (at32.all fun x => run (arrives 256 at256) 224 32 x) &&
  (at256.all fun x => run (arrives 1000 at1000) 744 256 x) &&
  (at1000.all fun x => run (arrives 5000 at5000) 4000 1000 x) &&
  (at5000.all fun x => run endpoint 5000 5000 x)

/- Separate kernel checks bound the memory used for reduction. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem stage1 :
    ((List.range' 9675 370).all fun x => x%3==0 || run (arrives 32 at32) 32 0 x)=true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem stage2 :
    (at32.all fun x => run (arrives 256 at256) 224 32 x)=true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem stage3 :
    (at256.all fun x => run (arrives 1000 at1000) 744 256 x)=true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem stage4 :
    (at1000.all fun x => run (arrives 5000 at5000) 4000 1000 x)=true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem stage5 :
    (at5000.all fun x => run endpoint 5000 5000 x)=true := by
  decide +kernel

theorem checked : batch=true := by
  rw [batch,stage1,stage2,stage3,stage4,stage5]
  rfl

end Classification.Decimal.Window

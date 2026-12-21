import Classification.OctalCellData

namespace Classification.Octal.Cubic

/-- k is the single-step coefficient plus 48. The prices are
    floor(5000 (7/8)^(51-k)), packed in 25-bit fields. -/
def rates : Nat :=
  0x55e2d5a5933d70706ae7312ec32584756069f29a2e5a4374479d82df4ce941a5a60cb278a59114c8707917b034fa5d172d888a23ebc46fb721f0e020d962105f1ae4299bc412342607f6d0837bfb41863de0aabb104ab1d820add00e4c0a06414402bc8e01327e008617203aaa2019aa700b3a9004e99e02263500f0b7806950402e132014285008d1a803dbb801b02000bd0e0052b600242fc00fd4e006ed200307c001536400947a0040f6001c6b800c6f00057080026140010a8800749c0033040016520009c4000445c001de8000d150005b900028100011860007ab00035b000177c000a4600047e0001f78000dc40006060002a2000127000081000038600018b0000ad00004b80002100000e700006500002c400013600008700003b00001a00000b600004f00002280000f000006a00002e000014000008c00003e00001b00000b80000500000240000100000070000030000014000009000004000001c00000c000005

def half (k : Nat) := (rates >>> (k*25))%33554432

def schedule : Nat :=
  0xb5e285af142d78a16798bae748573a42b9d214640e9d3264e993274c991da198978f42627a1313cf08b9710b8352b09a9584b501053cb129e5894f2c4740ee3a0771d03b8c8846392ac17dc90812e81bca800000

def credit (j : Nat) := (schedule >>> (j*21))%2097152
def fee (x : Nat) := credit (x/128)
def top (j : Nat) := (j+1)*128-1
def goal : Nat := 1490000
def index (b n : Nat) := b+(n/64+n/8%8+n%8)

/-- A doubtful upper estimate can be replaced with exact paths. -/
def run (tight : Bool) (b : Nat) : Nat → Nat → Nat → Bool
  | 0,x,p => decide (fee x≤p)
  | n+1,x,p =>
    if goal≤p then true else
    let k := index b n
    let v := (if tight then x+dig x else Cell.ceiling false x)+k
    if v<48 then true
    else if 4144≤v then decide (goal≤p+half k)
    else run tight b n (v-48) (p+2*half k)

def round (x b q n : Nat) := x-(x+b+q+6*(512-n))%7

/-- The initial slice contains at most nineteen positions in one phase. -/
def check (b n x p : Nat) : Bool :=
  run false b n x p || (List.range 19).all fun t =>
    decide (x<7*t) || run true b n (x-7*t) p

def fullCheck (j : Nat) :=
  (credit j==goal) ||
  (List.range 94).all (fun b => [3,5,6].all fun q =>
    check b 512 (round (top j) b q 512) (credit j))

def startCheck (n : Nat) :=
  (List.range 94).all fun b =>
    let k := index b n
    decide (94≤k) || [3,5,6].all fun q =>
      check b n (round (8+k) b q n) (half k)

end Classification.Octal.Cubic

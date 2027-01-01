import Init

/-!
Inverse propagation on the arithmetic progressions in CenteredCells §2.
The small executable definitions are independent of the input database.
The forward direction of their correctness is proved in separate files.
-/
namespace Classification.General.Center

def Q (b : Nat) := b^3
def V (b : Nat) := Q b / 2
def U (b : Nat) := Q b - V b

structure Job where
  b : Nat
  x : Nat
  ell : Nat
  g : Nat
  a : Int
  offsets : List Int

def Job.offset (J : Job) (p : Nat) : Int := J.offsets[p%J.ell]?.getD 0

def Job.phase (J : Job) (p : Nat) (i : Int) :=
  2^(((p:Int)+i) % J.ell).toNat * J.x % (J.b-1)

def Job.res (J : Job) (p : Nat) (i : Int) : Int :=
  ((J.phase p i : Int)+i-J.a+1) % ↑(J.b-1)

def floorAt (b : Nat) (r y : Int) := y-(y-r)%↑(b-1)

def sum3 (b y : Nat) := y%b + y/b%b + y/(b*b)

def previous (b : Nat) (w : Int) : Nat → Int → Int
  | 0, x => x
  | n+1, x =>
    if x < 0 || decide (x+sum3 b x.toNat ≤ w) then x
    else previous b w n (x-↑(b-1))

def last (b : Nat) (r w : Int) :=
  if w < r then r-↑(b-1)
  else previous b w 3 (floorAt b r (min w (↑(Q b)-1)))

structure Box where
  lo : Int
  hi : Int
  deriving Repr

def add (b : Nat) (l h : Int) (xs : List Box) :=
  if h < l then xs else
  match xs with
  | [] => [⟨l,h⟩]
  | v::vs =>
    if l ≤ v.hi+↑(b-1) then ⟨min l v.lo,max h v.hi⟩::vs
    else ⟨l,h⟩::v::vs

def inverse (b : Nat) (r shift adj : Int) (relax : Bool) (v : Box) (xs : List Box) :=
  let upper := v.hi-adj
  if upper < 0 then xs
  else if !relax && decide (↑(Q b)+3*↑(b-1) ≤ v.lo-adj) then xs
  else
    let bot := if relax then r else last b r (v.lo-adj-1)+↑(b-1)
    add b (shift+bot) (shift+last b r upper) xs

def sigma (b k : Nat) (i : Int) : Int :=
  if 0 ≤ i then sum3 b i.toNat
  else ↑((b-1)*k)-1-sum3 b (-1-i).toNat

def pull (J : Job) (p k : Nat) (i : Int) (ys : List Box) :=
  let b := J.b
  let r := J.res p i
  let neg := (r+1)%↑(b-1)
  let c := J.a - sigma b k i
  let start := [Box.mk (-4*↑(Q b)) (-↑(Q b)-1)]
  let a := -↑(Q b)+c+↑((b-1)*k)-1-3*↑(b-1)
  let below := ys.foldr (inverse b neg (-↑(Q b)) a (k==16)) start
  ys.foldr (inverse b r 0 c false) below

def guard (b k : Nat) (i : Int) (xs : List Box) :=
  let top := min ((Q b:Int) - 17*↑(b-1)) (i+Q b-b-1)
  let cutoff := if k=16 ∧ i ≤ b then min top (-1) else top
  xs.all fun v => decide (v.hi ≤ cutoff)

def run (J : Job) (p k : Nat) (start : Int) : Nat → List Box → Bool
  | 0, xs => guard J.b k start xs &&
    (k==16 || xs.all (fun v => decide (v.hi < start+J.offset p)))
  | n+1, xs =>
    if guard J.b k (start+↑(n+1 : Nat)) xs then
      run J p k start n (pull J p k (start+n) xs)
    else false

def initial (J : Job) (p : Nat) :=
  let b := J.b
  let y := (V b:Int)+J.offset (p+Q b)-1
  [Box.mk (-4*↑(Q b)) (floorAt b (J.res p (V b)) y)]

def check (J : Job) (p k : Nat) :=
  if k=16 then run J p k 0 (V J.b) (initial J p)
  else run J p k (-↑(U J.b)) (Q J.b) (initial J p)

def deficit (J : Job) (p : Nat) :=
  let b := J.b
  let y := (U b:Int)-J.offset p-1
  floorAt b (-1-J.res p (-↑(U b))) y

def terminal (b : Nat) (a : Int) : Nat → Int → Bool
  | 0, _ => false
  | t+1, v =>
    if 0 ≤ v ∧ v < Q b then
      let u := v+sum3 b v.toNat-a-sum3 b t
      if u < 0 then decide (0 < t) else terminal b a t u
    else false

def testPhase (J : Job) (p : Nat) :=
  let b := J.b
  decide (-↑(U b) < J.offset p ∧ J.offset p < ↑(V b)) &&
  terminal b J.a (U b) (deficit J p) &&
  (List.range 14).all (fun z => check J p (z+3))

def test (J : Job) :=
  (List.range J.ell).all fun p => if p%Nat.gcd J.ell (Q J.b)=J.g then testPhase J p else true

end Classification.General.Center

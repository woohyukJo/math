import Classification.General.SeedEval

/-!
In base 127 translate the three adjacent position cells by (q-1)Q.
The key consists of the translated position and two digit differences.
Each local map is checked once on all Q inputs, then used only on
an exact match of the entire key.
-/
namespace Classification.General.SeedEval.Long

open PeakWord

def Q := 127^3

structure Link where
  src : Nat
  left : Int
  right : Int
  dst : Nat

def links : List Link := [
  ⟨2030022,-1,1,4076925⟩,
  ⟨2028542,-1,1,4076737⟩,
  ⟨2028354,-1,1,4078251⟩,
  ⟨2029868,-1,1,4076617⟩,
  ⟨2028234,-1,1,4078389⟩,
  ⟨2030006,-1,1,4078405⟩,
  ⟨2030006,-1,-125,4078405⟩,
  ⟨2030022,125,1,4076925⟩,
  ⟨2030022,-1,-125,4076925⟩,
  ⟨2028542,125,1,4076737⟩,
  ⟨2028542,-1,-125,4078375⟩,
  ⟨2029992,125,1,4078251⟩,
  ⟨2028354,-1,-125,4076487⟩,
  ⟨2028104,125,1,4076617⟩,
  ⟨2029868,-1,-125,4073719⟩,
  ⟨2025336,125,1,4078389⟩,
  ⟨2028234,-1,-125,4074483⟩,
  ⟨2026100,125,1,4078405⟩,
  ⟨2030006,-1,-251,4074247⟩,
  ⟨2025864,251,1,4076925⟩,
  ⟨2030022,-1,-251,4076799⟩,
  ⟨2028416,251,1,4076737⟩,
  ⟨2028542,-1,-251,4073839⟩,
  ⟨2025456,251,1,4078251⟩,
  ⟨2028354,-1,-251,4076487⟩,
  ⟨2028104,251,1,4076617⟩,
  ⟨2029868,-1,-251,4073719⟩,
  ⟨2025336,251,1,4078389⟩,
  ⟨2028234,-1,-251,4068687⟩,
  ⟨2020304,251,1,4078405⟩,
  ⟨2030006,-1,-377,4062151⟩,
  ⟨2013768,377,1,2048451⟩]

def adj (left right : Int) (z : Nat) : Int :=
  if z < Q then left + sum4 127 z
  else if z < 2*Q then (sum4 127 (z-Q) : Int)
  else right + sum4 127 (z-2*Q)

def update (left right : Int) (i z : Nat) :=
  (z:Int)+adj left right z-2-sum4 127 i

def cell (left right : Int) : Nat → Nat → Nat → Nat
  | 0, _, z => z
  | n+1, i, z =>
    if z < 3*Q ∧ 0 ≤ update left right i z then
      cell left right n (i+1) (update left right i z).toNat
    else 3*Q

def valid (L : Link) :=
  decide (L.dst < 3*Q) && cell L.left L.right Q 0 L.src == L.dst

def applies (q z : Nat) (L : Link) :=
  L.src == z && L.left == (sum4 127 (q-1) : Int)-sum4 127 q &&
    L.right == (sum4 127 (q+1) : Int)-sum4 127 q

def track : Nat → Nat → Nat → Bool
  | 0, _, z => decide (z ≤ Q+UnitEval.floor 127)
  | n+1, q, z =>
    match links.find? (applies q z) with
    | none => false
    | some L =>
      if n = 0 then decide (L.dst ≤ Q+UnitEval.floor 127)
      else if Q ≤ L.dst then track n (q+1) (L.dst-Q) else false

def passed := links.all valid && track Q 1 2030022

/-- The shifted end of the long cell also uses a suffix at Q.
The high part 127^6 is carried into the initial phase index. -/
def tail (C : Case) :=
  if C.job.b = 127 then
    decide (C.survivor = 2030022 ∧ C.job.a+1 = -2) &&
      upper C.job (C.job.b^6+C.pick) C.job.b
  else true

end Classification.General.SeedEval.Long

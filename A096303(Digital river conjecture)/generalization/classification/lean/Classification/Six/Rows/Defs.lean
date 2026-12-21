import Classification.Six.Half.Second

namespace Classification.Six.Rows
open Clock

/-- The sign is the one used by Six.phase. Retain the exact normalized
    phase p rather than only its pair up to sign. -/
def Stamp (c p i : Nat) (w : Int) :=
  ((i:Int)+1-w-c)%5=((p*One.code (36-i%36)%5:Nat):Int)

structure State (h : Nat) (f : Nat → Nat) (c p i : Nat) (w : Int) : Prop where
  coeff : c≤4
  time : i≤6^h
  top : w<((6^h:Nat):Int)
  floor : -1-w≤(f (6^h-1-i):Int)
  endFloor : i=6^h → -1-w≤((5*h+10:Nat):Int)
  tag : Stamp c p i w

def point (h c i : Nat) (w : Int) :=
  pos R h ((4-c)*6^h+i) w

def Walk (h c i : Nat) (w : Int) (j : Nat) (z : Int) :=
  R.Reaches (Sort.inner h) (point h c i w) (point h c j z)

variable {h c p i j k : Nat} {w z v : Int} {f : Nat → Nat}

theorem Walk.refl (h c i w) : Walk h c i w i w := R.reachRefl _ _

theorem Walk.trans (a : Walk h c i w j z) (b : Walk h c j z k v) :
    Walk h c i w k v := R.reachTrans a b

theorem State.valid (s : Sort.Scale h f) (g : State h f c p i w) : Valid R h w := by
  have := s.high (6^h-1-i)
  have := g.floor
  have : 300*h+600<6^h := Reverse.growth R _ (by have := s.big;omega)
  exact ⟨by change -((6^h:Nat):Int)≤w;omega,g.top⟩

end Classification.Six.Rows

import Classification.Six.Sort.Two

namespace Classification.Six.Sort
open Clock

def ordinary (h : Nat) := 6^h-5*h-2
def localDrift (h d : Nat) := 6^h-5*h-1+d
def inA (z : Nat) := z%5=1 ∨ z%5=4

def sign (d i : Nat) (w : Int) :=
  (w-i-d)%5=side 2 i ∨ (w-i-d)%5+side 2 i=5

def jump (h d i : Nat) (w : Int) := trial R h 1 i w-(d:Int)

structure Carry (h : Nat) (f : Nat → Nat) (d i : Nat) (w : Int) : Prop where
  cost : d≤6
  time : i<6^h
  low : -1-w≤(f (6^h-1-i):Int)
  tag : sign d i w
  trail : 0≤w → ∃ j x, x≤floor h ∧ Tagged 2 1 d j x ∧ Track 1 d j x i w.toNat

variable {h d i : Nat} {f : Nat → Nat} {w : Int}

theorem Carry.bound (s : Scale h f) (g : Carry h f d i w) :
    w.toNat≤top h ∧ -1-w≤((6*h:Nat):Int) := by
  have := g.low
  have := s.high (6^h-1-i)
  refine ⟨?_,by omega⟩
  by_cases pos : 0≤w
  · obtain ⟨j,x,sm,tag,t⟩ := g.trail pos
    have := heightFit (h/10)
    have := s.big
    exact (longFloor (by unfold Kind;decide : Kind 2 1) (by omega : 2≤h/10)
      (by omega : 2*height (h/10)+1≤h) d (Nat.le_of_lt g.time) sm tag t).1
  omega

theorem Carry.valid (s : Scale h f) (g : Carry h f d i w) : Valid R h w := by
  have := g.bound s
  have := ample s
  change -((6^h:Nat):Int)≤w ∧ w<((6^h:Nat):Int)
  omega

theorem mark (g : sign d i w) (pos : 0≤w) : Tagged 2 1 d i w.toNat := by
  unfold sign side at g
  unfold Tagged phase side
  split at g <;> split <;> omega

theorem Carry.ofSmall (d0 : d≤6) (hi : i<6^h)
    (low : -1-w≤(f (6^h-1-i):Int)) (tag : sign d i w) (sm : w.toNat≤floor h) :
    Carry h f d i w :=
  ⟨d0,hi,low,tag,fun pos => ⟨i,_,sm,mark tag pos,.start⟩⟩

end Classification.Six.Sort

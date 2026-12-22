import Classification.Decimal.PairCycle.Front

namespace Classification.Decimal.PairCycle.Sort
open Clock

def Signed (c p i : Nat) (w : Int) :=
  (p=3 ∨ p=6) ∧ (w-(i:Int)+c-1)%9=if i%2=0 then (p:Int) else 9-(p:Int)

structure Scale (h : Nat) (f : Nat → Nat) : Prop where
  big : 96≤h
  low : ∀ t, 9*h+7≤f t
  high : ∀ t, f t≤11*h
  next : ∀ t x, x≤f (t+1) → x+D.s x+7≤f t+D.s t

structure State (h : Nat) (f : Nat → Nat) (c p i : Nat) (w : Int) : Prop where
  coeff : c≤1
  time : i≤10^h
  top : w<((10^h:Nat):Int)
  floor : -1-w≤(f (10^h-1-i):Int)
  endFloor : i=10^h → -1-w≤((9*h+7:Nat):Int)
  tag : Signed c p i w

def point (h c i : Nat) (w : Int) :=
  (11-c)*10^(h+h)+pos D h i w

def Walk (h c i : Nat) (w : Int) (j : Nat) (z : Int) :=
  D.Reaches (10^h-9*h-2) (point h c i w) (point h c j z)

variable {h c p i j k : Nat} {w z v : Int} {f : Nat → Nat}

theorem Walk.refl (h c i w) : Walk h c i w i w := D.reachRefl _ _

theorem Walk.trans (a : Walk h c i w j z) (b : Walk h c j z k v) :
    Walk h c i w k v := D.reachTrans a b

theorem State.valid (s : Scale h f) (g : State h f c p i w) : Valid D h w := by
  have := s.high (10^h-1-i)
  have := g.floor
  have : 300*h+600<10^h := Reverse.growth D _ (by have := s.big;omega)
  exact ⟨by change -((10^h:Nat):Int)≤w;omega,g.top⟩

theorem Signed.tag (a : Signed c p i w) (pos : 0≤w) : Tag c p i w.toNat := by
  unfold Tag
  obtain ⟨_,t⟩ := a
  split at t <;> split <;> omega

theorem scales : ∃ L, ∀ h≥L, ∃ f, Scale h f := by
  obtain ⟨T,g⟩ := Front.roofs
  refine ⟨T+96,?_⟩
  intro h hh
  obtain ⟨n,rfl⟩ : ∃ n, h=n+1 := ⟨h-1,by omega⟩
  obtain ⟨f,b⟩ := g n (by omega)
  exact ⟨f,by omega,b.low,b.high,b.next⟩

end Classification.Decimal.PairCycle.Sort

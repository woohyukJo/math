import Classification.Six.Front

namespace Classification.Six.Sort
open Clock

def Signed (c p i : Nat) (w : Int) :=
  (p=1 ∨ p=2) ∧ ((w-(i:Int)+c-1)%5=side p i ∨ (w-(i:Int)+c-1)%5+side p i=5)

structure Scale (h : Nat) (f : Nat → Nat) : Prop where
  big : 96≤h
  low : ∀ t, 5*h+10≤f t
  high : ∀ t, f t≤6*h
  next : ∀ t x, x≤f (t+1) → x+R.s x+6≤f t+R.s t

structure State (h : Nat) (f : Nat → Nat) (c p i : Nat) (w : Int) : Prop where
  coeff : 1≤c ∧ c≤2
  time : i≤6^h
  top : w<((6^h:Nat):Int)
  floor : -1-w≤(f (6^h-1-i):Int)
  endFloor : i=6^h → -1-w≤((5*h+10:Nat):Int)
  tag : Signed c p i w

def point (h c i : Nat) (w : Int) :=
  (2-c)*6^(h+h)+pos R h i w

def Walk (h c i : Nat) (w : Int) (j : Nat) (z : Int) :=
  R.Reaches (6^h-5*h-2) (point h c i w) (point h c j z)

variable {h c p i j k : Nat} {w z v : Int} {f : Nat → Nat}

theorem Walk.refl (h c i w) : Walk h c i w i w := R.reachRefl _ _

theorem Walk.trans (a : Walk h c i w j z) (b : Walk h c j z k v) :
    Walk h c i w k v := R.reachTrans a b

theorem State.valid (s : Scale h f) (g : State h f c p i w) : Valid R h w := by
  have := s.high (6^h-1-i)
  have := g.floor
  have : 300*h+600<6^h := Reverse.growth R _ (by have := s.big;omega)
  exact ⟨by change -((6^h:Nat):Int)≤w;omega,g.top⟩

theorem Signed.tag (a : Signed c p i w) (pos : 0≤w) : Tagged p c 0 i w.toNat := by
  obtain ⟨s,t⟩ := a
  refine ⟨s,?_⟩
  unfold phase side at *
  split at t <;> split <;> omega

theorem scales : ∃ L, ∀ h≥L, ∃ f, Scale h f := by
  obtain ⟨T,g⟩ := Reverse.sharp R 6 1
  refine ⟨T+100,?_⟩
  intro h hh
  obtain ⟨E,lim,rev⟩ := g (5*h+10) (by omega)
  change 6*E≤5*h+10 at lim
  obtain ⟨f,b⟩ := rev 6 (by decide)
  refine ⟨f,by omega,fun t => (b t).1,fun t => ?_,?_⟩
  · have := (b t).2.1;omega
  intro t x hx
  have u := (b t).2.2 x hx (by intro bad;cases bad)
  unfold ZeroCycle.Short.Radix.F at u;omega

def Advance (h : Nat) (f : Nat → Nat) :=
  ∀ {c p i : Nat} {w : Int}, State h f c p i w → i<6^h →
    trial R h c i w<((6^h:Nat):Int) →
    State h f c p (i+1) (trial R h c i w) ∧ Walk h c i w (i+1) (trial R h c i w)

theorem shortDigits {x : Nat} (hh : 96≤h) (low : x≤50*h) : R.s x≤h := by
  let p := h/5
  have : 300*p+600<6^p := Reverse.growth R _ (by unfold p;omega)
  have : R.s x≤5*p := R.lowDigits _ _ (by change x<6^p;unfold p at *;omega)
  unfold p at *;omega

end Classification.Six.Sort

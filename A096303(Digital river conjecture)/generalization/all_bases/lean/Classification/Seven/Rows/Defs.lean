import Classification.Seven.Terminal.Reduction
import Classification.Seven.Grid.Shift
import Classification.Seven.Late.Force
import Classification.Seven.Early.Trigger
import Classification.Seven.Lag

namespace Classification.Seven.Rows
open Clock

/-- The first state at an assigned index, and the input of the step
    that advances to the next index, may differ by one reset. -/
def Repeat (h c i : Nat) (u : Int) := ((7^h:Nat):Int)≤trial R h c i u

def current (h c i : Nat) (u : Int) :=
  if ((7^h:Nat):Int)≤trial R h c i u then trial R h c i u-(7^h:Nat) else u

def Code (c i : Nat) (u : Int) :=
  ((i:Int)+1-u-c)%6=2 ∨ ((i:Int)+1-u-c)%6=4

structure Scale (h : Nat) (f : Nat → Nat) : Prop where
  big : 10000≤h
  low : ∀ t, 6*h+10≤f t
  high : ∀ t, f t≤7*h
  next : ∀ t x, x≤f (t+1) → x+R.s x+7≤f t+R.s t

structure Flow (h c : Nat) (v : Nat → Int) : Prop where
  big : 10000≤h
  coeff : 2≤c ∧ c≤4
  low : ∀ i≤7^h, -1-v i≤((7*h:Nat):Int)
  high : ∀ i≤7^h, v i<((7^h:Nat):Int)
  code : ∀ i≤7^h, Code c i (v i)
  tick : ∀ i<7^h, v (i+1)=trial R h c i (current h c i (v i))

variable {h c i : Nat} {v : Nat → Int} {u : Int}

theorem scales : ∃ L, ∀ h≥L, ∃ f, Scale h f := by
  obtain ⟨T,g⟩ := Reverse.sharp R 7 1
  refine ⟨T+10000,?_⟩
  intro h hh
  obtain ⟨E,lim,rev⟩ := g (6*h+10) (by omega)
  change 7*E≤6*h+10 at lim
  obtain ⟨f,b⟩ := rev 7 (by decide)
  refine ⟨f,by omega,fun t => (b t).1,fun t => ?_,?_⟩
  · have := (b t).2.1;omega
  intro t x hx
  have u := (b t).2.2 x hx (by intro bad;cases bad)
  unfold ZeroCycle.Short.Radix.F at u;omega

theorem Code.tag (g : Code c i u) (pos : 0≤u) : Tagged c 0 i u.toNat := by
  unfold Tagged phase Code at *
  omega

theorem Flow.plain (g : Flow h c v) (lt : i<7^h) (no : ¬Repeat h c i (v i)) :
    v (i+1)=trial R h c i (v i) := by
  unfold Repeat at no
  rw [g.tick i lt,current,if_neg no]

theorem Flow.valid (g : Flow h c v) (le : i≤7^h) : Valid R h (v i) := by
  have hh := g.big
  have : 300*h+600<7^h := Reverse.growth R h (by omega)
  have := g.low i le
  change -((7^h:Nat):Int)≤v i ∧ _
  exact ⟨by omega,g.high i le⟩

theorem Flow.reset (g : Flow h c v) (lt : i<7^h) (r : Repeat h c i (v i)) :
    0≤current h c i (v i) ∧ current h c i (v i)<((6*h+c:Nat):Int) := by
  have := g.coeff
  have := g.big
  have : 300*h+600<7^h := Reverse.growth R h (by omega)
  have b := repeatSmall R (a:=c) (by change 6*h+c≤7^h;omega) (g.valid (Nat.le_of_lt lt)) r
  unfold Repeat at r
  rw [current,if_pos r]
  exact ⟨b.2.1,b.2.2.1⟩

end Classification.Seven.Rows

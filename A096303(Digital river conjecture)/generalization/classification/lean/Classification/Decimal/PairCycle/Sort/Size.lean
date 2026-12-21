import Classification.Decimal.PairCycle.Sort.Defs

namespace Classification.Decimal.PairCycle.Sort
open Clock
open Envelope (Track)

def floor (h : Nat) := 10^(h/10)
def cut (h : Nat) := 10^(2*(h/10)+10)
def peak (h : Nat) := 2*10^(h/10+4)

variable {h c p i j x y : Nat} {w : Int} {f : Nat → Nat}

theorem ample (s : Scale h f) :
    11*h+10≤floor h ∧ floor h≤peak h ∧ peak h<10^(h/5) ∧ 10^(h/5)<10^h ∧
    2*floor h+(9*h+1)*cut h<10^(h-1) := by
  have hh := s.big
  let b := h/10
  have fit : 9≤b ∧ h≤10*b+9 ∧ b+4<h/5 ∧ 3*b+11≤h-1 := by unfold b;omega
  have size : 300*b+600<10^b := Reverse.growth D _ (by omega)
  have bigger : 10^b≤10^(b+4) := D.pow_mono (by omega : b≤b+4)
  have small : 2*10^(b+4)<10^(h/5) := D.double (by omega : b+4<h/5)
  have big : 10^(h/5)<10^h := D.powStrict (by omega : h/5<h)
  have count := Nat.mul_le_mul_right (cut h) (by omega : 9*h+1≤10^b)
  have e : 10^b*cut h=10^(3*b+10) := by
    unfold cut;rw [← Nat.pow_add,show b+(2*(h/10)+10)=3*b+10 by unfold b;omega]
  rw [e] at count
  have : 10^b≤10^(3*b+10) := D.pow_mono (by omega : b≤3*b+10)
  have lim : 10^(3*b+11)≤10^(h-1) := D.pow_mono (by omega : 3*b+11≤h-1)
  rw [show 10^(3*b+11)=10*10^(3*b+10) from Nat.pow_succ'] at lim
  change 11*h+10≤10^b ∧ 10^b≤2*10^(b+4) ∧ 2*10^(b+4)<10^(h/5) ∧
    10^(h/5)<10^h ∧ 2*10^b+(9*h+1)*cut h<10^(h-1)
  omega

theorem gain (g : State h f c p i w) :
    (trial D h c i w).toNat≤w.toNat+(9*h+1) := by
  have top := g.top
  have := g.coeff
  have pos : 0<10^h := D.pow_pos _
  have : D.s w.toNat≤9*h := D.lowDigits h _ (by change _<10^h;omega)
  rw [trial];split
  · omega
  change (w+(9*h:Nat)+c-D.s (-1-w).toNat-D.s (i+1)).toNat≤_
  omega

def OnTime (h c i : Nat) := c=0 ∨ cut h≤i

theorem bounded (s : Scale h f) (hc : c≤1) (t : OnTime h c i) (hi : j≤10^h)
    (low : x≤floor h) (tag : Stamp 3 c 0 i x) (q : Track c 0 i x j y) :
    y≤peak h ∧ (j=10^h → y≤floor h) := by
  have hh := s.big
  rcases t with e|e
  · subst c
    exact longFloor (by omega : 3≤h/10) (by omega : 2*(h/10)+10≤h) (.inl rfl) hi low tag q
  exact late (by omega : 3≤h/10) (Nat.le_refl (2*(h/10)+10)) (by omega)
    (.inl ⟨rfl,by omega⟩) e hi low tag q

end Classification.Decimal.PairCycle.Sort

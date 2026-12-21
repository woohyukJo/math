import Classification.Six.Sort.Defs

namespace Classification.Six.Sort
open Clock

def floor (h : Nat) := 6^(h/10)
def cut (h : Nat) := 6^(2*height (h/10)+1)
def top (h : Nat) := 2*6^(height (h/10))

variable {h c p i j x y : Nat} {w : Int} {f : Nat → Nat}

theorem ample (s : Scale h f) :
    6*h+10≤floor h ∧ floor h≤top h ∧ top h<6^(h/5) ∧ 6^(h/5)<6^h ∧
    2*floor h+(5*h+2)*cut h<6^(h-1) := by
  have hh := s.big
  let b := h/10
  have bound := heightFit b
  have fit : 9≤b ∧ h≤10*b+9 ∧ height b<h/5 ∧ b+(2*height b+1)≤h-2 := by
    unfold b at *;omega
  have size : 300*b+600<6^b := Reverse.growth R _ (by omega)
  have bigger : 6^b≤6^(height b) := R.pow_mono (by omega : b≤height b)
  have small : 2*6^(height b)<6^(h/5) := R.double (by omega : height b<h/5)
  have big : 6^(h/5)<6^h := R.powStrict (by omega : h/5<h)
  have count := Nat.mul_le_mul_right (cut h) (by omega : 5*h+2≤6^b)
  have e : 6^b*cut h≤6^(h-2) := by
    unfold cut;rw [← Nat.pow_add];exact R.pow_mono fit.2.2.2
  have : 6^b≤6^(h-2) := R.pow_mono (by omega : b≤h-2)
  have lim : 6^(h-1)=6*6^(h-2) := by rw [← Nat.pow_succ',show (h-2).succ=h-1 by omega]
  change 6*h+10≤6^b ∧ 6^b≤2*6^(height b) ∧ 2*6^(height b)<6^(h/5) ∧
    6^(h/5)<6^h ∧ 2*6^b+(5*h+2)*cut h<6^(h-1)
  omega

theorem gain (g : State h f c p i w) :
    (trial R h c i w).toNat≤w.toNat+(5*h+2) := by
  have top := g.top
  have := g.coeff
  have pos : 0<6^h := R.pow_pos _
  have : R.s w.toNat≤5*h := R.lowDigits h _ (by change _<6^h;omega)
  rw [trial];split
  · omega
  change (w+(5*h:Nat)+c-R.s (-1-w).toNat-R.s (i+1)).toNat≤_
  omega

def OnTime (h c i : Nat) := c=1 ∨ cut h≤i

theorem bounded (s : Scale h f) (hc : 1≤c ∧ c≤2) (t : OnTime h c i) (hi : j≤6^h)
    (low : x≤floor h) (tag : Tagged 2 c 0 i x) (q : Track c 0 i x j y) :
    y≤top h ∧ (j=6^h → y≤floor h) := by
  have hh := s.big
  have := heightFit (h/10)
  have g : Kind 2 1 := by unfold Kind;decide
  rcases t with e|e
  · subst c
    exact longFloor g (by omega : 2≤h/10) (by omega : 2*height (h/10)+1≤h) 0 hi low tag q
  exact late g (by omega) (by omega : 2≤h/10) (Nat.le_refl (2*height (h/10)+1)) (by omega)
    e hi low tag q

end Classification.Six.Sort

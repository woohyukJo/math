import Classification.OctalHighStart
import Classification.OctalHighQuick
import Classification.OctalHighLocal

namespace Classification.Octal.High
open Ascend Envelope
variable {m x q : Nat}

/-- One extra coefficient-two leg creates a buffer before the next
    coefficient-four launch. -/
def Claim (m : Nat) := ∀ x, Near m (6*8^m) x → Tagged 2 3 0 0 x →
  ∃ j y, j≤3*8^m ∧ 16*8^m≤y ∧ Path 3 0 x j y

theorem extend (hm : 3≤m) (old : Claim m)
    (near : Near m (6*8^m) x) (tag : Tagged 2 3 0 0 x) :
    ∃ j y, j≤8*8^m ∧ 21*8^m≤y ∧ Path 3 0 x j y := by
  obtain ⟨j,v,t,h,g⟩ := old x near tag
  obtain ⟨l,w,s,b,r⟩ := legTwo hm (p:=3) (q:=16) (by decide) t h ((fromPath g).tagged tag)
  exact ⟨l,w,s,b,g.trans r⟩

theorem copy (hm : 3≤m) (old : Claim m)
    (pair : q=8 ∨ q=64) (near : Near m ((q+6)*8^m) x)
    (tag : Tagged 2 3 0 (8*8^m) x) :
    ∃ y, (q+19)*8^m≤y ∧ Path 3 (8*8^m) x (16*8^m) y := by
  have price : 3+O.s (8*8^m)=3+O.s (q*8^m) := by
    rw [Early.pref,Early.pref]
    rcases pair with rfl|rfl <;> rw [digEq _ (by decide)] <;> first | rfl | (rw [digEq _ (by decide)];decide)
  obtain ⟨V,S,b,size,digits,slack⟩ := near
  rw [Nat.add_mul] at b
  have top : q*8^m≤x := by omega
  obtain ⟨j,y,lim,high,path⟩ := extend hm old (x:=x-q*8^m)
    ⟨V,S,by omega,size,digits,slack⟩ (translated (i:=0) price top tag)
  have useTime (t : Nat) (lt : t<8*8^m) : O.s (8*8^m+t)=O.s (8*8^m)+O.s t := by
    exact Speed.prefixDigits (n:=m+1) (by rw [Nat.pow_succ'];exact Nat.dvd_refl _) (by rw [Nat.pow_succ'];exact lt)
  have usePos (z : Nat) (lt : z<20*8^m) :
      O.s (q*8^m+z)=O.s (q*8^m)+O.s z := by
    rcases pair with rfl|rfl
    · rw [← Nat.pow_succ',← Nat.one_mul (8^(m+1))]
      rw [Early.prefixRoom (p:=1) (m:=m+1) (t:=z)
        (by rw [show 8-1%8=7 by decide,Nat.pow_succ'];omega),Early.pref]
    · exact Speed.prefixDigits (n:=m+2) (by rw [Nat.pow_succ',Nat.pow_succ',← Nat.mul_assoc];exact Nat.dvd_refl _)
        (by rw [Nat.pow_succ',Nat.pow_succ'];omega)
  obtain ⟨k,w,t,u,r⟩ := Speed.translate price useTime usePos path lim (by omega)
  rw [Nat.add_zero,Nat.add_sub_of_le top] at r
  rw [← Nat.add_mul] at u
  have lo := r.order
  obtain ⟨v,b,g⟩ := Early.holdWide (i:=k) (p:=16) (q:=q+20) hm (by omega) (by omega) (by omega) u
  rw [show q+20-1=q+19 by omega] at b
  exact ⟨v,b,r.trans g⟩

end Classification.Octal.High

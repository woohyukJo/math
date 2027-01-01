import Classification.General.PreExtractGeometry

/-! Read six consecutive blocks of the signed clock. The index q counts down from five through zero. -/
namespace Classification.General.PreFast.Extract
open Matched
open PreResetInner (Trace)
open Sync Prices
variable {b l h g d e M v j m J L i n t u q k V : Nat}
  {A π p : Int} {z y : Nat → Int} {allow : Int → Prop}

def origin (b l h v q : Nat) :=
  (b^(h-1-(l+1))-1-(v-(5-q)))*b^(l+1)
def word (b l h d v : Nat) (z : Nat → Int) (q i : Nat) :=
  (↑(pivot b l d)+z (origin b l h v q+i)).toNat

namespace Scale
variable (a : Scale b l h d g M L) (w : Pattern b d e v)
include a w

theorem clock (small : q≤5) :
    origin b l h v q+(v-(5-q)+1)*b^(l+1)=b^(h-1) := by
  have := w.top
  have := w.pos
  have := a.field.1
  rw [origin,← Nat.add_mul,
    show b^(h-1-(l+1))-1-(v-(5-q))+(v-(5-q)+1)=b^(h-1-(l+1)) by omega]
  exact a.field.2

theorem next (small : q<5) :
    origin b l h v (q+1)+b^(l+1)=origin b l h v q := by
  have prev := a.clock w (q:=q+1) small
  have last := a.clock w (q:=q) (by omega)
  have := w.pos
  rw [show v-(5-(q+1))+1=v-(5-q)+1+1 by omega,Nat.succ_mul] at prev
  omega

theorem inside (small : q≤5) (hi : i≤b^(l+1)) :
    b^(h-1)-h*h+h ≤ origin b l h v q+i ∧ origin b l h v q+i<b^(h-1) ∧
    b^(h-1)≤origin b l h v q+i-h+b^(2*l+1) := by
  have := a.clock w small
  have := a.room
  have := a.upper
  have := w.top
  have := w.pos
  have := Nat.mul_le_mul_right (b^(l+1)) (by omega : 2≤v-(5-q)+1)
  have limit := Nat.mul_le_mul_right (b^(l+1)) (by omega : v-(5-q)+1≤b^5)
  have := Nat.pow_pos (n:=l+1) (by have := a.base;omega : 0<b)
  have extra : (b^5+1)*b^(l+1)=b^5*b^(l+1)+b^(l+1) := Nat.succ_mul _ _
  omega

theorem clock_price (small : q≤5) (lt : i<b^(l+1)) :
    PreResetInner.coeff b g e+↑((b-1)*h:Nat)-↑(b-d:Nat)-↑((b-1)*(l+1):Nat)-
      ↑(digits b (origin b l h v q+i))=↑(g+q:Nat)-↑(digits b i) := by
  have := a.base
  have hb : 2≤b := by omega
  have := a.wide
  have := a.field
  have := w.top
  have part := digits_complement hb (h-1-(l+1)) (v-(5-q)) (by omega)
  have old := w.change (5-q) (by omega)
  have sum : (b-1)*(h-1-(l+1))+(b-1)*(l+1)+(b-1)=(b-1)*h := by
    rw [← Nat.mul_add,← Nat.mul_succ,show (h-1-(l+1)+(l+1)).succ=h by omega]
  rw [origin,digits_prefix hb _ _ _ lt,PreResetInner.coeff]
  omega
end Scale

end Classification.General.PreFast.Extract

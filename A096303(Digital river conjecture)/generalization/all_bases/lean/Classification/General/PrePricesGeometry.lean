import Classification.General.PrePricesCount

/-! Two disjoint ranges of reset heights at each retained inner digit. All corresponding exponents are between half and one full word length. -/
namespace Classification.General.PreFast.Prices
open Sync FastGraph
variable {b g h L n q t u K W B J i d m j e k l C H D M V A : Nat}
open PreNearby.Spread
variable {R : Row} {x : Choice} {P Q : Nat → Prop}

def position (b l d J L : Nat) :=
  (b^l≤L ∧ L≤J*b^l) ∨ ((b-d+3)*b^l≤L ∧ L≤(b-1)*b^l)

def choiceAt (b l d J h : Nat) :=
  ∃ L, L+(b-1)*h=centre b l d ∧ position b l d J L

theorem InnerDigit.bounds (a : InnerDigit b d j m J) (hb : 128≤b) :
    J<b-d+3 ∧ b-d+3≤b-1 ∧ 1≤J ∧ J≤b ∧ 2*(b-d)≥b+1 := by
  have := a.top
  have := a.min
  have := a.small
  have := a.pos
  omega

theorem InnerDigit.fit (a : InnerDigit b d j m J) (hb : 128≤b)
    (wide : b*(l+2)≤b^l) :
    b^(l+1)≤centre b l d ∧ centre b l d<(b-1)*b^(l+1) := by
  have := a.min
  have := a.top
  have small := Nat.mul_le_mul (Nat.sub_le b 1) (show l+1≤l+1 by omega)
  have big := Nat.mul_le_mul_right (b^(l+1)) (by omega : b-d+2≤b-1)
  have := Nat.le_mul_of_pos_left (b^(l+1)) (by omega : 0<b-d)
  have := Nat.pow_le_pow_right (by omega : 0<b) (by omega : l≤l+1)
  have := Nat.pow_pos (n:=l+1) (by omega : 0<b)
  rw [Nat.add_mul] at big
  rw [Nat.mul_succ b (l+1)] at wide
  unfold centre;omega

theorem InnerDigit.span (a : InnerDigit b d j m J) (hb : 128≤b)
    (whereAt : position b l d J L) : b^l≤L ∧ L≤(b-1)*b^l := by
  obtain ⟨one,two,_,_,_⟩ := a.bounds hb
  have := Nat.mul_le_mul_right (b^l) (Nat.le_trans (Nat.le_of_lt one) two)
  have := Nat.le_mul_of_pos_left (b^l) (by omega : 0<b-d+3)
  unfold position at whereAt;omega

theorem InnerDigit.high (a : InnerDigit b d j m J) (hb : 128≤b)
    (selected : choiceAt b l d J h) : b^(l+1)≤2*h := by
  obtain ⟨L,eq,p⟩ := selected
  have last := (a.span hb p).2
  have cap := Nat.mul_le_mul_right (b^l) (Nat.sub_le b 1)
  rw [← Nat.pow_succ',Nat.succ_eq_add_one] at cap
  have bound := Nat.mul_le_mul_right (b^(l+1)) (a.bounds hb).2.2.2.2
  rw [show b+1=(b-1)+2 by omega,Nat.add_mul,Nat.mul_assoc 2] at bound
  unfold centre at eq
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0<b-1)
  rw [Nat.mul_left_comm _ 2];omega

theorem InnerDigit.amount (a : InnerDigit b d j m J) (hb : 128≤b) (wide : b*(l+2)≤b^l) :
    (J+(d-5))*b^l≤(b-1)*PreNearby.Spread.count (choiceAt b l d J) (b^(l+1))+2*(b-1) := by
  obtain ⟨one,two,lo,hi,_⟩ := a.bounds hb
  obtain ⟨start,endAt⟩ := a.fit hb wide
  have low := count_range hb start endAt lo hi
  have high := count_range hb start endAt two (Nat.sub_le b 1)
  have delta := Nat.mul_lt_mul_of_pos_right one (Nat.pow_pos (n:=l) (by omega : 0<b))
  have separate := disjoint (P:=Prices.range b l d 1 J) (Q:=Prices.range b l d (b-d+3) (b-1))
    (fun h l r => by obtain ⟨a,b,c,e⟩ := l;obtain ⟨f,g,j,k⟩ := r;omega) (b^(l+1))
  have more := mono (P:=fun h => Prices.range b l d 1 J h ∨ Prices.range b l d (b-d+3) (b-1) h)
    (Q:=choiceAt b l d J) (n:=b^(l+1)) (by
      rintro h _ (⟨L,e,a,b'⟩|⟨L,e,a,b'⟩)
      · rw [Nat.one_mul] at a;exact ⟨L,e,.inl ⟨a,b'⟩⟩
      exact ⟨L,e,.inr ⟨a,b'⟩⟩)
  rw [separate] at more
  have add := Nat.mul_le_mul_left (b-1) more
  rw [Nat.mul_add] at add
  rw [show J+(d-5)=J-1+((b-1)-(b-d+3)) by have := a.min;have := a.top;omega,Nat.add_mul]
  omega

end Classification.General.PreFast.Prices

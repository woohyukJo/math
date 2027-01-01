import Classification.General.PrePricesGeometry

/-! Different inner digits give disjoint intervals of outer exponents. The sum of their lengths loses at most two grid points per digit. -/
namespace Classification.General.PreFast.Prices
open Sync FastGraph
variable {b g h L n q t u K W B J i d m j e k l C H D M V A : Nat}
open PreNearby.Spread
variable {R : Row} {x : Choice} {P Q : Nat → Prop}

def chosen (b l : Nat) (R : Row) (n h : Nat) :=
  ∃ i<n, choiceAt b l (i+5) (get R.inside i).extra h

theorem separate (hb : 128≤b) {m' j' J' : Nat}
    (a : InnerDigit b d j m J) (a' : InnerDigit b e j' m' J') (lt : d<e)
    (one : choiceAt b l d J h) (two : choiceAt b l e J' h) : False := by
  obtain ⟨X,xx,p⟩ := one
  obtain ⟨Y,yy,r⟩ := two
  have := a.span hb p
  have := a'.span hb r
  have := a'.top
  have more := Nat.mul_le_mul_right (b^(l+1)) (by omega : b-e+1≤b-d)
  rw [Nat.succ_mul] at more
  have high := Nat.mul_le_mul_right (b^l) (Nat.sub_le b 1)
  rw [← Nat.pow_succ',Nat.succ_eq_add_one] at high
  unfold centre at xx yy;omega

theorem Plan.total (a : Plan b u R x) (hb : 128≤b) (wide : b*(l+2)≤b^l)
    (fit : n≤x.innerCount) :
    length R n*b^l ≤ (b-1)*count (chosen b l R n) (b^(l+1))+n*(2*(b-1)) := by
  induction n with
  | zero => simp [length]
  | succ n ih =>
    have prior := ih (by omega)
    have digit := (a.inner n fit).1
    have fee := digit.amount hb wide
    rw [Nat.add_sub_cancel] at fee
    let q := choiceAt b l (n+5) (get R.inside n).extra
    have parts : count (chosen b l R n) (b^(l+1))+count q (b^(l+1)) ≤
        count (chosen b l R (n+1)) (b^(l+1)) := by
      have diff : ∀ h, chosen b l R n h → q h → False := by
        rintro h ⟨i,hi,old⟩ this
        exact separate hb (a.inner i (by omega)).1 digit (by omega) old this
      rw [← disjoint diff]
      apply mono
      rintro h _ (⟨i,g,p⟩|p)
      · exact ⟨i,by omega,p⟩
      exact ⟨n,by omega,p⟩
    have both := Nat.mul_le_mul_left (b-1) parts
    rw [Nat.mul_add] at both
    rw [length,Nat.add_mul,Nat.succ_mul]
    unfold q at both
    omega

theorem Plan.supply (a : Plan b u R x) (hb : 128≤b) (wide : b*(l+2)≤b^l) :
    length R x.innerCount*b^(l+1) ≤ b*(b-1)*count (chosen b l R x.innerCount) (b^(l+1))+
      b*(x.innerCount*(2*(b-1))) := by
  have val := Nat.mul_le_mul_left b (a.total hb wide (Nat.le_refl _))
  rw [Nat.mul_left_comm b (length R x.innerCount),← Nat.pow_succ',Nat.succ_eq_add_one,
    Nat.mul_add,← Nat.mul_assoc b (b-1)] at val
  exact val

end Classification.General.PreFast.Prices

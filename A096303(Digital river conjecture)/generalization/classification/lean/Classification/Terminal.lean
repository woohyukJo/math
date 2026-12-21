import Classification.Recovery

namespace Classification.Terminal
open ZeroCycle.Short
variable (R : Radix)
local notation "b" => R.b
local notation "D" => R.D

/-- There are m full rows left before the carry. Carry offsets and
    the common target use the new drift d. -/
def Tail (h a d J : Nat) : Nat → Nat → Prop
  | 0,y => y<b^h ∧ R.Reaches d y J ∧ J<b^(h+h)
  | m+1,y => y<b^h ∧ ∃ z, y+R.s y=z+a+R.s m ∧ Tail h a d J m z

def row (h m y : Nat) := (b^h-m)*b^h+y

def mark (h t w : Nat) := (b^h-t)*b^h-1-w

variable {h a d u J m y z t w : Nat}

theorem before (left : m+1≤b^h) (small : y<b^h) :
    row R h (m+1) y<b^(h+h) := by
  have g := Nat.mul_le_mul_right (b^h) (show b^h-(m+1)+1≤b^h by omega)
  rw [Nat.succ_mul] at g
  rw [row,Nat.pow_add];omega

theorem rowStep (fit : D*h+a≤b^h) (left : m+1≤b^h) (small : y<b^h)
    (eq : y+R.s y=z+a+R.s m) :
    R.T (Clock.drift R h a) (row R h (m+1) y)=row R h m z := by
  have comp := R.complement h m left
  unfold row Radix.T Radix.F Clock.drift
  rw [R.prefixSum _ _ _ small,show b^h-(m+1)=b^h-1-m by omega,
    show b^h-m=b^h-1-m+1 by omega,Nat.succ_mul]
  omega

theorem lift (fit : D*h+a≤b^h) (left : m+1≤b^h)
    (reach : R.Reaches (Clock.drift R h a) u (row R h (m+1) y))
    (p : Tail R h a d J (m+1) y) : Gate.Chain R h a d 1 u J := by
  induction m generalizing y with
  | zero =>
    rw [Tail] at p
    obtain ⟨small,z,eq,t⟩ := p
    rw [Tail] at t
    rw [Gate.Chain]
    refine ⟨z,⟨_,reach,before R left small,?_⟩,?_⟩
    · have g := rowStep R fit left small eq
      rw [show row R h 0 z=b^(h+h)+z by rw [row,Nat.sub_zero,← Nat.pow_add]] at g
      exact g
    rw [Gate.Chain];exact t.2
  | succ m ih =>
    rw [Tail] at p
    obtain ⟨small,z,eq,t⟩ := p
    apply ih (by omega) (y:=z) _ t
    exact R.reachTrans reach ⟨1,rowStep R fit left small eq⟩

theorem resetStep (fit : D*h+a≤b^h) (early : t<b^h) (small : w<b^h)
    (eq : y+a+1+w+R.s w+R.s t=D*h) (pos : 1≤t) :
    R.T (Clock.drift R h a) (mark R h t w)=row R h (t-1) y := by
  have c := R.complement h t early
  have f := R.complement h w small
  have g : b^h-t=b^h-1-t+1 := by omega
  have id : mark R h t w=(b^h-1-t)*b^h+(b^h-1-w) := by
    rw [mark,g,Nat.succ_mul];omega
  unfold Radix.T Radix.F Clock.drift row
  rw [id,R.prefixSum _ _ _ (by omega),show b^h-(t-1)=b^h-t+1 by omega,
    Nat.succ_mul,g,Nat.succ_mul]
  omega

theorem fromMark (fit : D*h+a≤b^h) (early : t<b^h) (remaining : 2≤t)
    (small : w<b^h) (eq : y+a+1+w+R.s w+R.s t=D*h)
    (hit : R.Reaches (Clock.drift R h a) u (mark R h t w))
    (tail : Tail R h a d J (t-1) y) : Gate.Chain R h a d 1 u J := by
  have step : R.Reaches (Clock.drift R h a) u (row R h (t-1) y) :=
    R.reachTrans hit ⟨1,resetStep R fit early small eq (by omega)⟩
  rw [show t-1=t-2+1 by omega] at step tail
  exact lift R fit (by omega) step tail

end Classification.Terminal

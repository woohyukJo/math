import Classification.Seven.Terminal.Defs

namespace Classification.Seven.Terminal
open Clock

variable {h t a w z : Nat}

private theorem space (hh : 10000≤h) : 1368*h<7^h := by
  have : 300*(h-1)+600<7^(h-1) := Reverse.growth R _ (by omega)
  rw [show 7^h=7*7^(h-1) by rw [← Nat.pow_succ',show (h-1).succ=h by omega]]
  omega

/-- The repeated row begins at a negative displacement. Its next
    physical step enters the following row with displacement 6h−z. -/
private theorem afterRepeat (hh : 10000≤h) (row : a+t=7^h)
    (ht : t≤228) (hw : w≤8) (hz : z≤24) (fee : 2+w+R.s w+R.s t=z) :
    R.T (drift R h 1) (pos R h a ((7^h+w:Nat):Int))=(a+1)*7^h+(6*h-z) := by
  have room := space hh
  have mul : a*7^h=(a-1)*7^h+7^h := by
    rw [← Nat.succ_mul,show (a-1).succ=a by omega]
  have eq : pos R h a ((7^h+w:Nat):Int)=(a-1)*7^h+(7^h-1-w) := by
    unfold pos
    change (((a+1)*7^h:Nat)-1-((7^h+w:Nat):Int) : Int).toNat=_
    rw [Nat.succ_mul a];omega
  have clock : R.s (7^h-1-t)+R.s t=6*h := R.complement h t (by change t<7^h;omega)
  rw [show 7^h-1-t=a-1 by omega] at clock
  have dig : R.s (7^h-1-w)+R.s w=6*h := R.complement h w (by change w<7^h;omega)
  have split : R.s ((a-1)*7^h+(7^h-1-w))=R.s (a-1)+R.s (7^h-1-w) :=
    R.prefixSum _ h _ (by change _<7^h;omega)
  rw [eq]
  change _+R.s ((a-1)*7^h+(7^h-1-w))+(7^h-6*h-1)=_
  rw [split,Nat.succ_mul a]
  omega

/-- Traverse every remaining row with a nonnegative suffix. Its cost
    is at most 19 per step and its gain is at most 6h. -/
private theorem finishRows {n a y : Nat} (hh : 10000≤h)
    (row : a+(n+1)=7^h) (count : n+1≤227)
    (low : 19*(n+1)≤y) (high : y+(n+1)*(6*h)<7^h) :
    Gate.Cross R (h+h) (drift R h 1) (a*7^h+y) (finish (n+1) y) := by
  have size := space hh
  rw [Nat.succ_mul n] at high
  have cost : R.s n≤18 := R.lowDigits 3 _ (by change n<343;omega)
  have digits : R.s y≤6*h := R.lowDigits h _ (by change y<7^h;omega)
  have clock : R.s (7^h-1-n)+R.s n=6*h := R.complement h n (by change _<7^h;omega)
  rw [show 7^h-1-n=a by omega] at clock
  have split : R.s (a*7^h+y)=R.s a+R.s y := R.prefixSum _ h _ (by change y<7^h;omega)
  have update : R.T (drift R h 1) (a*7^h+y)=(a+1)*7^h+next n y := by
    change a*7^h+y+R.s (a*7^h+y)+(7^h-6*h-1)=_
    rw [split,Nat.succ_mul a,next]
    omega
  rw [finish]
  cases n with
  | zero =>
    refine ⟨_,R.reachRefl _ _,?_,?_⟩
    · change a*7^h+y<7^(h+h)
      rw [Nat.pow_add,← row,Nat.succ_mul a]
      omega
    change _=7^(h+h)+_
    rw [update,show a+1=7^h by omega,Nat.pow_add,finish]
  | succ n =>
    obtain ⟨b,reach,small,last⟩ := finishRows (n:=n) (a:=a+1) (y:=next (n+1) y)
      hh (by omega) (by omega) (by unfold next;omega) (by unfold next;omega)
    exact ⟨b,R.reachTrans ⟨1,update⟩ reach,small,last⟩
termination_by n

theorem endpoint {h t w z : Nat} (hh : 10000≤h)
    («case» : (t=228 ∧ w=4 ∧ z=22) ∨ (t=186 ∧ w=8 ∧ z=24)) :
    Gate.Cross R (h+h) (drift R h 1) (pos R h (7^h-t) ((7^h+w:Nat):Int))
      (finish (t-1) (6*h-z)) := by
  have fee : 2+w+R.s w+R.s t=z := by
    rw [digEq w (by omega),digEq t (by omega)]
    rcases «case» with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide
  have size := space hh
  have enter := afterRepeat hh (by omega : 7^h-t+t=7^h) (by omega) (by omega) (by omega) fee
  have budget : 6*h-z+(t-2+1)*(6*h)<7^h := by
    have := Nat.mul_le_mul_right (6*h) (by omega : t-2+1≤227)
    omega
  obtain ⟨b,reach,small,last⟩ := finishRows (a:=7^h-t+1) (n:=t-2) (y:=6*h-z)
    hh (by omega) (by omega) (by omega) budget
  rw [show t-1=t-2+1 by omega]
  exact ⟨b,R.reachTrans ⟨1,enter⟩ reach,small,last⟩

end Classification.Seven.Terminal

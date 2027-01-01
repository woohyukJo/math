import Classification.General.RadixCrossActive

/-! Select one nonnegative adjusted price per crossed level. All later descents start from a cubic bound with a coefficient independent of the order. -/
namespace Classification.General.Radix
namespace Crossing
open Matched

variable {b k h j i m n t r u z w y F K H E L M R Q U W V N a d s p q l lo hi : Nat}
  {D A π : Int} {allow : Int → Prop} {x : Nat → Nat}

structure Trip (b k W M E : Nat) (A : Int) (allow : Int → Prop) where
  lo : Nat
  hi : Nat
  x : Nat → Nat
  p : Int
  lead : Nat
  over : Nat
  hit : PortionHit b A (b^(k+1)) lo hi x lead over
  ok : allow p
  phase : PortionPhase b A lo hi x p
  start : x lo≤W*b^k+E*(k+1)^3
  time : hi<(M+1)*b^k

def margin (b E k : Nat) (A : Int) := (E+b+A.natAbs+1)*(k+2)^3
def nextBudget (b K E : Nat) (A : Int) := (K+1)^(b*b)*((E+b+A.natAbs+2)*8)

theorem margin_size (b E k : Nat) (A : Int) :
    E*(k+2)^3≤margin b E k A ∧ (b-1)*(k+2)+A.toNat≤margin b E k A := by
  have power := Nat.pow_le_pow_right (by omega : 0<k+2) (by decide : 1≤3)
  rw [Nat.pow_one] at power
  have := Nat.mul_le_mul (Nat.sub_le b 1) power
  have := Nat.le_mul_of_pos_right A.natAbs (by omega : 0<(k+2)^3)
  unfold margin
  simp only [Nat.add_mul,Nat.one_mul]
  omega

theorem next_size (b K E k : Nat) (A : Int) :
    launchBound b K (margin b E k A)≤nextBudget b K E A*(k+1)^3 := by
  have pow := Nat.pow_le_pow_left (by omega : k+2≤2*(k+1)) 3
  rw [Nat.mul_pow] at pow
  have pos := Nat.pow_pos (n:=3) (by omega : 0<k+2)
  rw [launchBound,nextBudget,Nat.mul_assoc,Nat.mul_assoc (E+b+A.natAbs+2)]
  apply Nat.mul_le_mul_left
  have first : margin b E k A+1≤(E+b+A.natAbs+2)*(k+2)^3 := by
    rw [Nat.succ_mul];unfold margin;omega
  exact Nat.le_trans first (Nat.mul_le_mul_left _ pow)

structure Slice (tr : Trip b (k+1) W M E A allow) (D : Int) (K i : Nat) where
  t : Nat
  r : Nat
  lo : tr.lo≤t
  lt : t<r
  hi : r≤tr.hi
  seg : Stretch b k i A tr.p tr.x t r
  prior : ∀ l, tr.lo≤l → l<r → tr.x l<(i+1)*b^(k+1)
  active : Starts b k i A D t
  entry : tr.x t-i*b^(k+1)≤nextBudget b K E A*(k+1)^3

theorem Trip.slice (tr : Trip b (k+1) W M E A allow) (hb : 2≤b)
    (rotate : Rotates (b^k) allow) (peak : LinearPeak b D K allow)
    (room : nextBudget b K E A*(k+1)^3<b^(k+1)) (left : W≤i) (small : i<b) :
    Nonempty (Slice tr D K i) := by
  have bound := Nat.lt_of_le_of_lt (next_size b K E k A) room
  have sizes := margin_size b E k A
  have mag : margin b E k A<b^(k+1) := Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos K)))) bound
  have initial : tr.x tr.lo≤i*b^(k+1)+margin b E k A :=
    Nat.le_trans tr.start (Nat.add_le_add (Nat.mul_le_mul_right _ left) sizes.1)
  have under : tr.x tr.lo<(i+1)*b^(k+1) := by rw [Nat.succ_mul];omega
  have order := Nat.le_of_lt tr.hit.nonempty
  have top : tr.hi≤b^(k+2) := by have := tr.hit.clock;exact Nat.le_of_add_right_le (Nat.le_of_eq this)
  have high : (i+1)*b^(k+1)≤tr.x tr.hi :=
    Nat.le_trans (Nat.mul_le_mul_right _ small)
      (by rw [← Nat.pow_succ'];exact Nat.le_of_add_right_le (Nat.le_of_eq tr.hit.hit.symm))
  obtain ⟨r,l,u,endpt,prior⟩ := WidePrice.crossing order under high
  have fresh (t : Nat) (start : tr.lo≤t) (stop : t<r) (low : tr.x t<i*b^(k+1)) :
      tr.x (t+1)≤i*b^(k+1)+margin b E k A := by
    have head := tr.hit.below t start (by omega)
    have cost : digits b (tr.x t)≤(b-1)*(k+2) := digits_power_bound hb head
    have step := tr.hit.portion t start (by omega)
    unfold Chart.positive at step;omega
  obtain ⟨l',early,le,init,above⟩ := UnitTurn.last_entry (Nat.le_of_lt l)
    initial fresh (by rw [Nat.succ_mul] at endpt;omega)
  have cut : Stretch b k i A tr.p tr.x l' r :=
    ⟨le,by omega,tr.hit.portion.restrict early u,tr.phase.restrict early u,
      above,fun t low => prior t (by omega),endpt⟩
  obtain ⟨s,lo,lt,act,paid⟩ := cut.active hb small rotate peak tr.ok init bound
  exact ⟨s,r,by omega,lt,u,
    ⟨by omega,by omega,tr.hit.portion.restrict (by omega) u,tr.phase.restrict (by omega) u,
      fun t low => above t (by omega),fun t low => prior t (by omega),endpt⟩,
    prior,act,Nat.le_trans paid (next_size b K E k A)⟩
end Crossing

end Classification.General.Radix

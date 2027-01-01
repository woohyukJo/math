import Classification.General.PreFamilyRead
import Classification.General.PreResetInner

/-! Read the four complete words in chronological order. Complementation gives the reset rule exactly, including equality at the pivot. -/
namespace Classification.General.PreFast
open Matched PreTag
variable {b g k h n l m i j J V K L d w t lo u v R M H s r Z C A q e F S D T W : Nat}
  {allow : Int → Prop} {p π : Int} {x y : Nat → Nat}

namespace Sync

def update (b h d g a L t w : Nat) : Int :=
  if w<pivot b h d then Chart.positive b (g+a:Nat) t w
  else Chart.positive b (g+a:Nat) t (w-pivot b h d)+↑L

structure Word (b h d g a L : Nat) (allow : Int → Prop) (f : Nat → Nat) : Prop where
  step : ∀ i<b^(h+1), (f (i+1):Int)=update b h d g a L i (f i)
  phase : ∃ p, allow p ∧ PortionPhase b (g+a:Nat) 0 (b^(h+1)) f p

def block (b h d k : Nat) (x : Nat → Nat) (q i : Nat) :=
  read b h d k x (start b h k q+i)

namespace Sheet
variable (z : Sheet b h d g C V k x)
include z

theorem time (q4 : q≤3) (small : i<b^(h+1)) :
    digits b (start b h k q+i)+q+(b-1)*(h+1)=(b-1)*k+digits b i := by
  have := z.room.base
  have endAt := (z.room.origin z.ord q4).1
  have full := digits_complement (by omega : 2≤b) k (start b h k q+i) (by
    rw [Nat.succ_mul] at endAt;omega)
  have tail := digits_complement (by omega : 2≤b) (h+1) i small
  have part := digits_prefix (by omega : 2≤b) q (h+1) (b^(h+1)-1-i) (by omega)
  rw [digits_small (by omega) q (by omega)] at part
  rw [Nat.succ_mul] at endAt
  rw [show b^k-1-(start b h k q+i)=q*b^(h+1)+(b^(h+1)-1-i) by omega,part] at full
  omega

theorem inside (q4 : q≤3) (small : i≤b^(h+1)) :
    b^k≤start b h k q+i+4*b^(h+1) ∧ start b h k q+i≤b^k ∧
    x (start b h k q+i)+pivot b h d=b^(k+1)+block b h d k x q i ∧
    floor b h d k≤2*block b h d k x q i ∧
    block b h d k x q i≤pivot b h d+bill b h := by
  have := z.room.origin z.ord q4
  have := Nat.mul_le_mul_right (b^(h+1)) (by omega : q+1≤4)
  exact ⟨by omega,by omega,z.span _ (by omega) (by omega)⟩

theorem move (q4 : q≤3) (small : i<b^(h+1)) :
    (block b h d k x q (i+1):Int) =
      update b h d g (d+q) (floor b h d k) i (block b h d k x q i) := by
  have hb := z.room.base
  have lim := z.room.top
  have pos := z.room.digit
  have time := z.time q4 small
  have now := z.inside q4 (Nat.le_of_lt small)
  have next := z.inside q4 (i:=i+1) small
  rw [← Nat.add_assoc] at next
  have step := z.step _ now.1 (by omega)
  unfold Chart.positive at step
  rw [Nat.mul_succ] at time
  unfold update
  split
  · rename_i low
    have first := digits_complement (by omega : 2≤b) (k+1) (x (start b h k q+i)) (by omega)
    have price := PreResetInner.complement (a:=b-d) (l:=h+1)
      (by omega : 2≤b) (by omega) (show block b h d k x q i<(b-d)*b^(h+1) from low)
    rw [Nat.mul_succ] at first price
    rw [show b^(k+1)-1-x (start b h k q+i)=pivot b h d-1-block b h d k x q i by omega] at first
    change digits b (pivot b h d-1-_)+_= _ at price
    unfold Chart.positive;omega
  next high =>
    have := z.room.balance z.ord
    have := z.room.deep z.ord
    have cost := Nat.mul_le_mul (Nat.sub_le b 1) (by omega : h+1≤h+2)
    have high' := pow_grows (by omega : 2≤b) (k+1)
    have lt : block b h d k x q i-pivot b h d < b^(k+1) := by
      unfold bill at *;omega
    have price := digits_prefix (by omega : 2≤b) 1 _ _ lt
    rw [Nat.one_mul,digits_small (by omega) 1 (by omega),
      show b^(k+1)+(block b h d k x q i-pivot b h d)=x (start b h k q+i) by omega] at price
    unfold Chart.positive;omega
end Sheet
end Sync

end Classification.General.PreFast

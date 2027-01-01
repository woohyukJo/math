import Classification.General.PreWrapTag
import Classification.General.PreWrapAgreement

/-! A failed outer digit supplies an ordinary comparison at the next price and a second, tightly timed hit. No choice of a common reset value is assumed. -/
namespace Classification.General.PreFast.Sync
open Matched
open Physical.Pre.Outer (Cost)
variable {b g k h n l m i j J V K L d w t lo hi u v R M H s q a T W C e B N U P Y X Z I J' Y' F G : Nat}
  {allow : Int → Prop} {p π A : Int} {x y : Nat → Nat} {f : Nat → Nat → Nat}

def steps (b d : Nat) := b-(d+2)

structure Passage (b h g n : Nat) (allow : Int → Prop) (p : Int) (lo : Nat)
    (x : Nat → Nat) : Prop where
  start : lo≤n*b^h
  height : 20*x lo≤b^(h+1)
  path : ExactPortion b (g+1:Nat) lo (n*b^h) x
  ok : allow p
  phase : PortionPhase b (g+1:Nat) lo (n*b^h) x p

def NextHit (b h g d z : Nat) :=
  ∃ s y, y 0=z ∧ (d+1)*b^h≤s ∧ s<(d+2)*b^h ∧
    ExactPortion b (g+(d+2):Nat) 0 s y ∧ Cross b h d y 0 s

structure Witness (b h g d e : Nat) (allow : Int → Prop) (π : Int)
    (p : Int) (lo : Nat) (x : Nat → Nat) : Prop where
  pass : Passage b h g (steps b d) allow p lo x
  low : (b-d-(d+2)-e)*b^(h+1)<x (steps b d*b^h)
  high : x (steps b d*b^h)<(b-d-(d+1))*b^(h+1)
  next : NextHit b h g d (x (steps b d*b^h))
  endTag : PreTag.roll b (3*b^(h+1)+steps b d*b^h) p=π%↑(b-1)

theorem witness (r : Setup b h g allow) (test : OuterDigit b d j m e)
    (bad : ¬EndsLate b h d g allow π) :
    ∃ p lo x, Witness b h g d e allow π p lo x := by
  apply Classical.byContradiction
  intro none
  apply bad
  intro L f z
  apply Classical.byContradiction
  intro no
  obtain ⟨⟨t,one⟩,⟨s,two⟩⟩ := z.pair r test no
  have hb := r.base
  have := test.top
  have := test.min
  have ht := one.high
  have lt : t<b^(h+1) := by
    have := Nat.mul_le_mul_right (b^h) (by omega : d+3≤b)
    rw [← Nat.pow_succ',Nat.succ_eq_add_one] at this
    omega
  have beginAt := one.low
  rw [show d+3-1=d+2 by omega] at beginAt
  have limit : (d+2)*b^h+steps b d*b^h=b^(h+1) := by
    rw [steps,← Nat.add_mul,Nat.add_sub_of_le (by omega : d+2≤b),← Nat.pow_succ']
  have first := z.frame r test (by decide : 3≤3)
  obtain ⟨p,ok,run,phase⟩ := first.suffix (by omega : d+2<b) (by omega : (d+2)*b^h≤t+1)
    lt (Nat.le_refl _) (fun i l u => one.last i l (by omega))
  rw [show (↑(g+(d+3):Nat):Int)-↑(d+2:Nat)=↑(g+1:Nat) by omega,
    show b^(h+1)-(d+2)*b^h=steps b d*b^h by omega] at run phase
  let i := t+1-(d+2)*b^h
  let x := drop ((d+2)*b^h) 0 (f 3)
  have start : i≤steps b d*b^h := by unfold i;omega
  have init : 20*x i≤b^(h+1) := by
    unfold x i
    rw [drop_eval _ _ (by omega),Nat.sub_zero]
    exact Nat.le_trans (Nat.mul_le_mul_left 20 (first.reset one.cross.atLevel lt).1) (z.small r)
  have endAt : x (steps b d*b^h)=f 3 (b^(h+1)) := by
    unfold x;rw [drop,limit,Nat.sub_zero]
  have final := phase _ start (Nat.le_refl _)
  change Chart.Normal b (g+1:Nat) ⟨steps b d*b^h,x (steps b d*b^h)⟩ p at final
  rw [endAt] at final
  have tag := z.shifted_tag p final (by omega)
  rw [← z.next 2 (by decide)] at endAt
  obtain ⟨l,u⟩ := z.narrow r test two
  apply none
  refine ⟨p,i,x,⟨start,init,run,ok,phase⟩,by rwa [endAt],by rwa [endAt],?_,tag⟩
  have price := (z.word 2 (by decide)).ordinary two.cross.right two.cross.before
  have time := two.low
  rw [show d+2-1=d+1 by omega] at time
  exact ⟨s,f 2,endAt.symm,time,two.high,price,two.cross⟩

end Classification.General.PreFast.Sync

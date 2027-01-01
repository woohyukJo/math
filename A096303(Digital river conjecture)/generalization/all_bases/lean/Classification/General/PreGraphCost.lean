import Classification.General.PreGraphMiddle

/-! The last high observation of an intermediate path gives a terminal graph vertex with a lower bound on its depth and a two-sided bound on the remaining duration. -/
namespace Classification.General.PreFast.FastGraph
open Matched Chain
open PreTerminal (Mark Seen Event)
variable {b h g k r F l i j q d n t K L U N W M lo hi u v s H T Y : Nat}
  {allow : Int → Prop} {p A π : Int} {x y : Nat → Nat} {c a e : Mark} {P : Mark → Prop}

open Sync (Located Charge OuterDigit steps EndsLate)

theorem Middle.pay (m : Middle b h g n l u allow p lo x) (r' : Rules b h g L allow P)
    (room : 10*(K+u+4)+3*b≤10*n) :
    ∃ i c, 2≤i ∧ i+l≤n ∧ 10*(n-i)<10*(u+3)+3*b ∧
      Located b h i lo (n*b^h) x c ∧ (transfer b h g L allow).ends K c := by
  have hb := r'.wide.layer.base
  have := m.short
  have := m.loss
  have first : ∃ a, High b h 2 lo x a := by
    apply Classical.byContradiction
    intro low
    have := m.after r' (Nat.le_refl 2) (by omega) low
    omega
  have endAt : Low b h (n-2+1) lo x := by
    rintro ⟨a,last⟩
    have := m.gap r' last (by omega) (by omega)
    omega
  have run := m.run r'
  obtain ⟨i,left,right,bad,c,a,deep⟩ := run.first_low (i:=n-2) (by omega) (by omega)
    (Nat.mul_le_mul_right _ (by omega)) first endAt
  have limit : 10*(n-u)<10*(i+3)+3*b := by
    by_cases long : i+1+3≤n
    · exact m.after r' (by omega) long bad
    omega
  have next := m.gap r' a (by omega) (by omega)
  have cut := Nat.mul_le_mul_right (b^h) (by omega : i≤n)
  have mark := run.marked cut left (by omega) a
  obtain ⟨mild,t,event⟩ := a
  have time := event.clock
  refine ⟨i,c,left,next,by omega,⟨mark.1,by omega,t,event.ord,by omega,time,event.value⟩,
    ?_,deep.2⟩
  exact (transfer b h g L allow).restrict deep.1 (by omega)

theorem outer_cost {e : Nat} (setup : Sync.Setup b h g allow) (rules : Rules b h g L allow P)
    (test : OuterDigit b d j T e)
    (room : 10*(K+(d+e)+4)+3*b≤10*steps b d)
    (bad : ¬EndsLate b h d g allow π) :
    ∃ c t, (transfer b h g L allow).ends K c ∧ d-1≤t ∧
      10*t<10*(d+e+3)+3*b ∧ d+3+t≤b ∧ Charge b h g d t c π := by
  obtain ⟨p,lo,x,z⟩ := Sync.witness setup test bad
  have hb := setup.base
  have := test.min
  have := test.top
  have m : Middle b h g (steps b d) (d-1) (d+e) allow p lo x := by
    refine ⟨z.pass,Nat.sub_le _ _,by omega,?_,?_⟩
    · rw [show steps b d-(d+e)=b-d-(d+2)-e by unfold steps;omega]
      exact z.low
    rw [show steps b d-(d-1)=b-d-(d+1) by unfold steps;omega]
    exact z.high
  obtain ⟨i,c,left,right,width,mark,pay⟩ := m.pay rules room
  refine ⟨c,steps b d-i,pay,by omega,width,?_,?_⟩
  · unfold steps at *;omega
  exact z.charge hb test.min test.top rules.wide.layer.keep (by omega) (by omega) mark

end Classification.General.PreFast.FastGraph

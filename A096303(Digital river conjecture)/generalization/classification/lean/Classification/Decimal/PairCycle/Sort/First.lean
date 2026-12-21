import Classification.Decimal.PairCycle.Sort.Defs

namespace Classification.Decimal.PairCycle.Sort
open ZeroCycle.Short

/-- Select the first crossing along a path reaching the far side.
    Its last input is still in the suffix, so the crossing lifts. -/
private theorem crossing {d k u v : Nat} (small : u<10^k)
    (hit : D.Reaches d u v) (high : 10^k≤v) :
    ∃ w, 10^k+w≤v ∧ Gate.Cross D k d u w := by
  obtain ⟨n,h⟩ := hit
  induction n generalizing u with
  | zero => change u=v at h;omega
  | succ n ih =>
    let t := D.T d u
    change Radix.iter (D.T d) n t=v at h
    by_cases stay : t<10^k
    · obtain ⟨w,le,x,p,lt,eq⟩ := ih stay h
      exact ⟨w,le,x,D.reachTrans (D.reachStep _ _) p,lt,eq⟩
    have := D.iterLower d t n
    rw [h] at this
    exact ⟨t-10^k,by omega,u,D.reachRefl _ _,small,
      (Nat.add_sub_of_le (show 10^k≤t by omega)).symm⟩

private theorem pairLabel {x d y : Nat}
    (label : (x+d)%9=3 ∨ (x+d)%9=6) (hit : D.Reaches d x y) :
    (y+d)%9=3 ∨ (y+d)%9=6 := by
  obtain ⟨n,e⟩ := hit
  have g := table10.invariant D.nontriv (by decide) (by decide) d x n
  rw [Gate.termIter,e] at g
  have key : ∀ r : Fin 9, decLabel r.val=3 ↔ r.val=3 ∨ r.val=6 := by decide
  have iff (t : Nat) : decLabel (t%9)=3 ↔ t%9=3 ∨ t%9=6 :=
    key ⟨_,Nat.mod_lt _ (by decide)⟩
  exact (iff _).mp (g.trans ((iff _).mpr label))

theorem first : ∃ L, ∀ h≥L, ∀ x≤9*10^(h+h),
    ((x+(10^h-9*h-2))%9=3 ∨ (x+(10^h-9*h-2))%9=6) →
    ∃ v, v≤10^h+9*h+7 ∧ (v%9=3 ∨ v%9=6) ∧
      (v%9=3 → v≤11*h ∨ 10^(h-1)≤v) ∧
      D.Reaches (10^h-9*h-2) x (10*10^(h+h)+v) := by
  obtain ⟨L,sep⟩ := Front.separation
  refine ⟨L+10,?_⟩
  intro h hh x small label
  let d := 10^h-9*h-2
  let H := 10^h+9*h+7
  have grow : 300*h+600<10^h := Reverse.growth D h (by omega)
  have room : H<10^(h+h) := by
    have : 10^(h+1)≤10^(h+h) := D.pow_mono (by omega : h+1≤h+h)
    rw [Nat.pow_succ] at this
    unfold H;omega
  have positive : 0<d := by unfold d;omega
  obtain ⟨u,low,left⟩ := D.entry (d:=d) (B:=H) (.inl positive) small (by
    intro t ht
    have : D.s t≤9*(h+h+1) := D.lowDigits _ _ (by
      change t<10^(h+h+1);rw [Nat.pow_succ];omega)
    unfold H d;omega)
  have hu := Nat.lt_of_le_of_lt low room
  have nine : D.s 9=9 := D.small _ (by decide)
  obtain ⟨v,lim,right⟩ := D.entry (d:=d+D.s 9) (B:=H) (.inl (by omega))
    (Nat.le_of_lt hu) (by
      intro t ht
      have : D.s t≤9*(h+h) := D.lowDigits _ _ ht
      unfold H d;omega)
  obtain ⟨w,le,cross⟩ := crossing hu right (Nat.le_add_right _ _)
  have reach : D.Reaches d x (10*10^(h+h)+w) := D.reachTrans left (Gate.crossLift D cross)
  have stamp := pairLabel label reach
  have wt := power (h+h)
  have wp := power h
  refine ⟨w,by change w≤H;omega,by unfold d at *;omega,?_,reach⟩
  intro lab
  obtain ⟨t,g,_,e⟩ := cross
  have localHit : D.Reaches (d+D.s 9) u (10^(h+h)+w) :=
    D.reachTrans g ⟨1,e⟩
  obtain ⟨n,rfl⟩ : ∃ n, h=n+1 := ⟨h-1,by omega⟩
  rw [show d+D.s 9=Front.drift n by unfold d Front.drift;omega,Nat.pow_add] at localHit
  exact sep n (by omega) u w low localHit lab

end Classification.Decimal.PairCycle.Sort

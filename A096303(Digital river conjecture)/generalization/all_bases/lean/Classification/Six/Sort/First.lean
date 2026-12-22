import Classification.Six.Sort.Carry

namespace Classification.Six.Sort
open ZeroCycle.Short

/-- Select the first crossing along a path reaching the far side.
    Its last input is still in the suffix, so the crossing lifts. -/
private theorem crossing {d k u v : Nat} (small : u<6^k)
    (hit : R.Reaches d u v) (high : 6^k≤v) :
    ∃ w, 6^k+w≤v ∧ Gate.Cross R k d u w := by
  obtain ⟨n,h⟩ := hit
  induction n generalizing u with
  | zero => change u=v at h;omega
  | succ n ih =>
    let t := R.T d u
    change Radix.iter (R.T d) n t=v at h
    by_cases stay : t<6^k
    · obtain ⟨w,le,x,p,lt,eq⟩ := ih stay h
      exact ⟨w,le,x,R.reachTrans (R.reachStep _ _) p,lt,eq⟩
    have := R.iterLower d t n
    rw [h] at this
    exact ⟨t-6^k,by omega,u,R.reachRefl _ _,small,
      (Nat.add_sub_of_le (show 6^k≤t by omega)).symm⟩


structure Layout (e h V N n : Nat) : Prop where
  high : 3≤V
  cutoff : n<(6*V-2)*6^(h+h)
  room : ∀ x<(6*V-2)*6^(h+h), R.s x+e≤6^(h+h)
  prior : e+R.s (6*V-2)=6^h-5*h+1
  before : e+R.s (6*V-1)=Front.drift (h-1)
  main : e+R.s V=ordinary h
  shifts : ∀ i<18, e+R.s (6*V+i)+1=ordinary h+1+R.s i
  boundary : (6*V+18)*6^(h+h)=N*6^(6^(h-1)+1+(h+h))
  drift : e+R.s N=6^(h-1)-5*(h-1)-4

def Input (h v : Nat) :=
  v≤6^h+5*h+3 ∧ v%5≠1 ∧ (v%5=0 ∨ v%5=2 → v≤6*h ∨ 6^(h-1)≤v)

theorem first : ∃ L, ∀ h≥L, ∀ {e V N n x}, Layout e h V N n → x≤n → (x+e)%5≠0 →
    ∃ v, Input h v ∧ R.Reaches e x (6*V*6^(h+h)+v) := by
  obtain ⟨T,sep⟩ := Front.separation
  refine ⟨T+96,?_⟩
  intro h hh e V N n x l hx unit
  let H := 6^h+5*h+3
  have big := l.high
  have grow : 300*h+600<6^h := Reverse.growth R h (by omega)
  have room : H<6^(h+h) := by
    have : 6^(h+1)≤6^(h+h) := R.pow_mono (by omega : h+1≤h+h)
    rw [Nat.pow_succ] at this
    unfold H;omega
  have permitted : Permitted e x := by unfold Permitted;omega
  obtain ⟨u,low,entry⟩ := Gate.arrival R (w:=H) permitted
    (Nat.lt_of_le_of_lt hx l.cutoff) l.room (by
      have := l.prior
      change e+R.s (6*V-2)+5*(h+h)≤H+1
      unfold H;omega)
  have left : R.Reaches e x ((6*V-1)*6^(h+h)+u) := by
    rw [show 6*V-1=6*V-2+1 by omega];exact entry
  let d := e+R.s (6*V-1)
  have drift : d=6^h-5*h+2 := by
    have g := l.before
    rw [Front.drift,Nat.sub_add_cancel (by omega : 1≤h)] at g
    exact g
  have hu := Nat.le_trans low (Nat.le_of_lt room)
  obtain ⟨z,lim,right⟩ := R.entry (d:=d) (B:=H) (.inl (by omega)) hu (by
    intro t ht
    have : R.s t≤5*(h+h) := R.lowDigits _ _ ht
    unfold H;omega)
  obtain ⟨v,le,cross⟩ := crossing (Nat.lt_of_le_of_lt low room) right (Nat.le_add_right _ _)
  have reach : R.Reaches e x (6*V*6^(h+h)+v) := by
    have p := Gate.crossLift R (q:=6*V-1) (e:=e) cross
    rw [Nat.sub_add_cancel (by omega : 1≤6*V)] at p
    exact R.reachTrans left p
  refine ⟨v,⟨by unfold H at *;omega,?_,?_⟩,reach⟩
  · obtain ⟨i,g⟩ := reach
    have t := table6.invariant R.nontriv (by decide) (by decide) e x i
    have p : (6*V*6^(h+h)+v+e)%5=(v+(e+R.s (6*V)))%5 :=
      Gate.labelPrefix R (by decide : 5 ∣ R.b-1) e (6*V) (h+h) v
    rw [Gate.termIter,g,p] at t
    have eq := l.shifts 0 (by decide)
    simp only [Nat.add_zero,R.s_zero] at eq
    have := power h
    simp only [unitLabel,if_neg unit] at t
    unfold ordinary at eq
    split at t <;> omega
  intro lab
  obtain ⟨t,r,_,step⟩ := cross
  have p : R.Reaches d u (6^(h+h)+v) := R.reachTrans r ⟨1,step⟩
  rw [Nat.pow_add,show d=Front.drift (h-1) from l.before] at p
  have result := sep (h-1) (by omega) u v
  rw [Nat.sub_add_cancel (by omega : 1≤h)] at result
  exact result low p lab

end Classification.Six.Sort

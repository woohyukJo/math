import Classification.Decimal.Front.Result

namespace Classification.Decimal

/-- The width is at least eighteen fifths of the digit length of the
    right endpoint. The left endpoint is aligned modulo nine. -/
theorem tripleIntervals (e n : Nat) :
    ∃ a w k z, n<a ∧ n≤w ∧ a+w<10^k ∧ 18*k≤5*w ∧ 9 ∣ a+e ∧
      ∀ t≤w, ¬3 ∣ t → ∃ j, term 10 e (a+t) j=z := by
  obtain ⟨L,g⟩ := lastThree
  obtain ⟨s,l,big,τ,place⟩ := scales e (L+n+e+64) (by omega) (by omega)
  obtain ⟨M,k,high,size,digit,post,coeff⟩ := compact place
  let B := 10^(s.h+s.h)
  let a := (M-2)*B+3
  let Q := 10^(s.h-1)
  let w := 4*Q+81*s.h-3
  have pow : 10^s.h=10*Q := by unfold Q;rw [← Nat.pow_succ',show (s.h-1).succ=s.h by omega]
  have grow : 300*(s.h-1)+600<Q := Reverse.growth D _ (by omega)
  have room : 10^s.h≤B := D.pow_mono (by omega : s.h≤s.h+s.h)
  have start : n<a := by
    have := Nat.le_mul_of_pos_left B (by omega : 0<M-2)
    unfold a;omega
  have bound : a+w<10^k := by
    have eq : (M-2)*B+2*B=M*B := by rw [← Nat.add_mul,Nat.sub_add_cancel (by omega : 2≤M)]
    change M*B≤10^k at size
    unfold a w;omega
  have drift : e+D.s (M-2)=Clock.drift D s.h 4 := by
    have := coeff 2 (by decide)
    change _=10^s.h-9*s.h-4;omega
  have lab (t : Nat) :
      (a+t+e)%9=(3+t+Clock.drift D s.h 4)%9 := by
    unfold a B
    rw [Nat.add_assoc _ 3 t,← drift]
    exact Gate.labelPrefix D (by decide) _ _ _ _
  have init : 9 ∣ a+e := by
    have q := lab 0
    rw [Nat.add_zero,Nat.add_zero] at q
    have := power s.h
    change (a+e)%9=(3+(10^s.h-9*s.h-4))%9 at q
    omega
  refine ⟨a,w,k,(M+1)*B+s.target,start,by unfold w;omega,bound,by unfold w;omega,init,?_⟩
  intro t lim unit
  have label := unitLabelOf (by omega : ¬3 ∣ a+t+e)
  rw [lab] at label
  have small : 3+t≤4*Q+81*s.h := by unfold w at lim;omega
  have entry : Entry s 2 (3+t) := ⟨by change _≤10^s.h+9*s.h;omega,label,doubled _⟩
  have chain := g s (by omega) (3+t) entry (.inl small)
  have full := Gate.chainLift D high post coeff (by decide : 3≤4) chain
  rw [show M+1-3=M-2 by omega] at full
  obtain ⟨j,p⟩ := full
  refine ⟨j,?_⟩
  unfold a
  rw [Nat.add_assoc _ 3 t]
  change term D.b e _ j=_
  rw [Gate.termIter]
  exact p

end Classification.Decimal

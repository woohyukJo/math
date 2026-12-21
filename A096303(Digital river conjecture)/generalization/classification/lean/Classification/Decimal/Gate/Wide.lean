import Classification.Decimal.Gate.Result

namespace Classification.Decimal

/-- Place the carry with a prefix of controlled length. -/
theorem compact {e τ : Nat} {s : Scale} (place : Gate.Placement D e s.h 2 s.d τ) :
    ∃ M k, 5≤M ∧ M*10^(s.h+s.h)≤10^k ∧ 9*k≤10^s.h+25*s.h ∧
      e+D.s (M+1)=s.d ∧ ∀ j≤4, e+D.s (M-j)+9*s.h+(2+j)=10^s.h := by
  obtain ⟨_,lower,tail,bal⟩ := place
  change s.d+9*τ+9*s.h+2=10^s.h+1 at bal
  let r := s.d-e-1
  let N := D.ones (r+1)
  let M := N*10^τ-1
  obtain ⟨weight,sm,lo⟩ := D.onesSpec (r+1)
  have nb : 0<N := by unfold N;omega
  have bt : 10≤10^τ := D.pow_mono (by omega : 1≤τ)
  have one := Nat.le_mul_of_pos_left (10^τ) nb
  have mb : 5≤M := by unfold M;omega
  have size : s.d≤2*s.h := by
    have grow : 10^s.n≤10^s.a := D.pow_mono (by have := s.gap;have := s.gap';omega : s.n≤s.a)
    have := s.height
    have := s.change
    have := s.room
    omega
  refine ⟨M,r+1+τ+(s.h+s.h),mb,?_,by unfold r;omega,?_,?_⟩
  · rw [Nat.pow_add 10 (r+1+τ),Nat.pow_add 10 (r+1)]
    exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.sub_le _ _)
      (Nat.mul_le_mul_right _ (by exact Nat.le_of_lt sm : N≤10^(r+1))))
  · rw [show M+1=N*10^τ by unfold M;omega]
    have d : D.s (N*10^τ)=r+1 := by
      have t : D.s (N*10^τ+0)=D.s N+D.s 0 := D.prefixSum N τ 0 (D.pow_pos _)
      rw [Nat.add_zero,D.s_zero,Nat.add_zero] at t
      exact t.trans weight
    rw [d];unfold r;omega
  intro j hj
  have b : D.s (M-j)+j=r+9*τ := Gate.before D r τ j tail hj
  unfold r at *;omega

/-- The width is at least nine tenths of the digit length of the
    right endpoint. The left endpoint is aligned modulo nine. -/
theorem wideIntervals (e n : Nat) :
    ∃ a w k z, n<a ∧ n≤w ∧ a+w<10^k ∧ 9*k≤10*w ∧ 9 ∣ a+e ∧
      ∀ t≤w, ¬3 ∣ t → ∃ j, term 10 e (a+t) j=z := by
  obtain ⟨L,g⟩ := lastTwo
  obtain ⟨s,l,big,τ,place⟩ := scales e (L+n+e+64) (by omega) (by omega)
  obtain ⟨M,k,high,size,digit,post,coeff⟩ := compact place
  let B := 10^(s.h+s.h)
  let a := (M-1)*B+2
  let Q := 10^(s.h-1)
  let w := Q+81*s.h-2
  have pow : 10^s.h=10*Q := by unfold Q;rw [← Nat.pow_succ',show (s.h-1).succ=s.h by omega]
  have grow : 300*(s.h-1)+600<Q := Reverse.growth D _ (by omega)
  have room : 10^s.h≤B := D.pow_mono (by omega : s.h≤s.h+s.h)
  have start : n<a := by
    have := Nat.le_mul_of_pos_left B (by omega : 0<M-1)
    unfold a;omega
  have bound : a+w<10^k := by
    have eq : (M-1)*B+B=M*B := by rw [← Nat.succ_mul,show (M-1).succ=M by omega]
    change M*B≤10^k at size
    unfold a w;omega
  have drift : e+D.s (M-1)=Clock.drift D s.h 3 := by
    have := coeff 1 (by decide)
    change _=10^s.h-9*s.h-3;omega
  have lab (t : Nat) :
      (a+t+e)%9=(2+t+Clock.drift D s.h 3)%9 := by
    unfold a B
    rw [Nat.add_assoc _ 2 t,← drift]
    exact Gate.labelPrefix D (by decide) _ _ _ _
  have init : 9 ∣ a+e := by
    have q := lab 0
    rw [Nat.add_zero,Nat.add_zero] at q
    have := power s.h
    change (a+e)%9=(2+(10^s.h-9*s.h-3))%9 at q
    omega
  refine ⟨a,w,k,(M+1)*B+s.target,start,by unfold w;omega,bound,by unfold w;omega,init,?_⟩
  intro t lim unit
  have label := unitLabelOf (by omega : ¬3 ∣ a+t+e)
  rw [lab] at label
  have small : 2+t≤Q+81*s.h := by unfold w at lim;omega
  have entry : Entry s 1 (2+t) := ⟨by change _≤10^s.h+9*s.h;omega,label,doubled _⟩
  have chain := g s (by omega) (2+t) entry (.inl small)
  have full := Gate.chainLift D high post coeff (by decide : 2≤4) chain
  rw [show M+1-2=M-1 by omega] at full
  obtain ⟨j,p⟩ := full
  refine ⟨j,?_⟩
  unfold a
  rw [Nat.add_assoc _ 2 t]
  change term D.b e _ j=_
  rw [Gate.termIter]
  exact p

end Classification.Decimal

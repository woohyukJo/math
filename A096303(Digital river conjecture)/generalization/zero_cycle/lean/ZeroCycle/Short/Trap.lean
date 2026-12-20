import ZeroCycle.Short.TerminalGap
import ZeroCycle.Short.TrapBlock
namespace ZeroCycle.Short.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

theorem trapEnd {v : Nat → Nat} {l j : Nat} (hj : R.p₀≤j) (cover : l+R.span≤b^(j+1))
    (flow : R.Diagonal l (b^(j+1)) v) (phase : R.InPhase l (b^(j+1)) v)
    (high : ∀ i≤R.span, v (b^(j+1)-i) ≤ R.P+2*R.B) :
    v (b^(j+1))+R.Δ ≤ R.P := by
  let T := b^(j+1)
  let y := fun i => (R.P:Int)-1-v (T-i)
  have u := R.Psize
  have d := R.low
  have t := R.Llarge
  have a := R.pBound
  have sm : R.span≤4*R.B := by unfold span;split <;> omega
  have m := Nat.mul_le_mul_left D (show R.p₀+1 ≤ j+1 by omega)
  rw [Nat.mul_succ D R.p₀] at m
  have g : R.Rising y := by
    constructor
    · intro i hi
      have := high i hi
      unfold y T;omega
    · intro i hi
      let r := T-(i+1)
      obtain ⟨p,e⟩ := phase r (by unfold r T;omega) (by unfold r T;omega)
      obtain ⟨q,c⟩ := R.powPhase R.p₀
      obtain ⟨k,h⟩ := R.powPhase (j+1)
      change (R.P:Int)=_ at c
      change (T:Int)=_ at h
      unfold y r at *
      exact ⟨q-p-k,by rw [Int.mul_sub,Int.mul_sub];omega⟩
    · intro i hi neg
      let r := T-(i+1)
      have eq : r+1=T-i := by unfold r T;omega
      have hr : l≤r ∧ r<T := by unfold r T;omega
      have e := flow r hr.1 hr.2
      have c := R.complement (j+1) i (by omega)
      rw [show b^(j+1)-1-i=r by unfold r T;omega] at c
      have v1 := R.lowDigits 4 i (by omega)
      have v2 := high (i+1) hi
      change v r ≤ _ at v2
      change (R.P:Int)-1-v r<0 at neg
      let w := v r-R.P
      have low : w<R.P ∧ w<b^4 := by unfold w;omega
      have z := R.prefixSum 1 R.p₀ w low.1
      change R.s (1*R.P+w)=_ at z
      rw [show 1*R.P+w=v r by unfold w;omega,R.small 1 R.nontriv] at z
      change (R.P:Int)-1-v r+(D*(R.p₀+1):Nat)-2-
        R.s (-1-((R.P:Int)-1-v r)).toNat ≤ (R.P:Int)-1-v (T-i)+R.s i
      rw [show (-1-((R.P:Int)-1-v r)).toNat=w by unfold w;omega,Nat.mul_succ]
      rw [eq] at e
      unfold F at e
      omega
    intro i hi pos
    let r := T-(i+1)
    have eq : r+1=T-i := by unfold r T;omega
    have hr : l≤r ∧ r<T := by unfold r T;omega
    change 0≤(R.P:Int)-1-v r at pos
    have e := flow r hr.1 hr.2
    have c := R.complement (j+1) i (by omega)
    rw [show b^(j+1)-1-i=r by unfold r T;omega] at c
    have z := R.complement R.p₀ (v r) (by change _<R.P;omega)
    change R.s (R.P-1-v r)+_=_ at z
    rw [eq] at e
    unfold F at e
    change (R.P:Int)-1-v r+D-1+R.s ((R.P:Int)-1-v r).toNat ≤ _
    rw [show ((R.P:Int)-1-v r).toNat=R.P-1-v r by omega]
    unfold y
    omega
  have t' := R.terminalGap g
  unfold y T at t'
  rw [Nat.sub_zero] at t'
  omega

theorem trap {l n : Nat} {v : Nat → Nat} (hn : R.p₀≤n) (lt : l≤b^n)
    (flow : R.Diagonal l (b^n) v) (phase : R.InPhase l (b^n) v)
    (lag : ∀ i, l≤i → i≤b^n → v i<i) (init : v l≤R.trapH) :
    v (b^n)+R.Δ ≤ R.P := by
  induction hn with
  | refl => exact R.firstTrap lt flow phase lag init
  | @step n hn ih =>
    change R.p₀≤n at hn
    change l≤b^(n+1) at lt
    have len := R.pow_mono (by omega : n≤n+1)
    have start (h : l≤b^n) : v (b^n)+R.Δ≤R.P :=
      ih h (fun i a u => flow _ a (by change _<b^(n+1);omega))
        (fun i a u => phase _ a (by change _≤b^(n+1);omega))
        (fun i a u => lag _ a (by change _≤b^(n+1);omega))
    let Q := b^n
    have endEq : b^(n+1)=(D+1)*Q := by rw [← R.base,Nat.pow_succ,Nat.mul_comm]
    have pos := R.dPos
    have blocks (d : Nat) (hd : 1≤d) (hu : d≤D) :
        ∀ i≤Q, l≤d*Q+i → v (d*Q+i)≤R.P+2*R.B ∧
          (i=Q → v (d*Q+i)≤R.P+R.H) := by
      induction hd with
      | refl =>
        intro i hi a
        apply R.trapBlock hn flow phase init 1 (by omega) hu _ i hi a
        · have f := Nat.mul_le_mul_right Q pos
          change 1*Q≤D*Q at f
          change 1*Q+i≤b^(n+1)
          rw [endEq,Nat.succ_mul D]
          omega
        simp only [Nat.one_mul,if_true]
        exact start
      | @step d hd prev =>
        intro i hi a
        change 1≤d at hd
        apply R.trapBlock hn flow phase init (d+1) (by omega) hu _ i hi a
        · have f := Nat.mul_le_mul_right Q hu
          change d.succ*Q+i≤b^(n+1)
          rw [endEq,Nat.succ_mul D]
          omega
        intro h
        rw [if_neg (by omega : d+1≠1)]
        change v ((d+1)*Q)≤_
        rw [Nat.succ_mul]
        rw [Nat.succ_mul] at h
        exact (prev (by omega) Q (by omega) h).2 rfl
    by_cases late : b^(n+1)<l+R.span
    · exact R.shortGrowth (t:=b^(n+1)) lt flow init (by have := R.gapSize;omega)
    apply R.trapEnd hn (by omega) flow phase
    intro i hi
    have q : R.P ≤ Q := R.pow_mono hn
    have a := R.gapSize
    have q' : R.span≤Q := by
      have := R.Llarge
      have m : b^4≤Q := R.pow_mono (by have := R.pBound;omega)
      unfold span;split <;> omega
    have e : b^(n+1)-i=D*Q+(Q-i) := by rw [endEq,Nat.succ_mul D];omega
    rw [e]
    exact (blocks D pos (by omega) _ (by omega) (by omega)).1

end ZeroCycle.Short.Radix

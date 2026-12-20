import ZeroCycle.Short.Long
namespace ZeroCycle.Short.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

def trapH := 3*(b^R.k₀-1)

theorem pBound : 6≤R.p₀ ∧ R.p₀≤9 ∧ R.k₀+1≤R.p₀ := by
  unfold p₀ k₀;split <;> omega

theorem gapSize :
    R.trapH+b^5<R.P ∧ R.Δ+2*R.B≤b^5 ∧ R.trapH+(D*R.p₀+1)*R.span+R.Δ<R.P := by
  have l := R.low
  have u := R.maxD
  unfold trapH P Δ span M B k₀ p₀
  rw [R.base]
  rcases (show D=5 ∨ D=6 ∨ D=7 ∨ D=8 ∨ D=9 ∨ D=10 ∨ D=11 ∨ D=12 ∨ D=13 ∨ D=14 ∨ D=15 by omega) with
    e|e|e|e|e|e|e|e|e|e|e <;> rw [e] <;> decide +kernel

theorem shortGrowth {v : Nat → Nat} {l t : Nat} (lt : l≤t)
    (h : R.Diagonal l t v) (init : v l≤R.trapH)
    (span : t-l≤R.span) : v t+R.Δ≤R.P := by
  have budget := R.gapSize.2.2
  have aux (j : Nat) (u : l≤j) (w : j≤t) :
      v j ≤ R.trapH+(D*R.p₀+1)*(j-l) := by
    induction u with
    | refl => exact Nat.le_trans init (Nat.le_add_right _ _)
    | @step i hi ih =>
      change l≤i at hi
      have a := ih (by omega)
      have p := Nat.mul_lt_mul_of_pos_left (by omega : i-l < R.span)
        (by omega : 0<D*R.p₀+1)
      have bnd := R.lowDigits R.p₀ (v i) (by change _<R.P;omega)
      have e := h i hi w
      unfold F at e
      rw [show i.succ-l=i-l+1 by omega,Nat.mul_succ,Nat.succ_eq_add_one]
      omega
  have := aux t lt (by omega)
  have := Nat.mul_le_mul_left (D*R.p₀+1) span
  omega

theorem subTrap {A l : Nat} {v : Nat → Nat} (e : A+b^5=R.P) (low : v l<A)
    (h : R.Diagonal l R.P v) (phase : R.InPhase l R.P v) (p : 6≤R.p₀)
    (lag : ∀ i, l≤i → i≤R.P → v i<i)
    (cost : ∀ i<b^5, R.s (A+i)=D*(R.p₀-5)+R.s i) :
    R.Lag 5 (fun i => if l≤A+i then (v (A+i):Int)-A else -1) := by
  have pos := R.pow_pos 5
  let N := b^5
  let y := fun i => if l≤A+i then (v (A+i):Int)-A else -1
  have z : R.Lag 5 y := by
    constructor
    · intro i hi
      change i≤N at hi
      unfold y
      split
      · have := lag (A+i) (by omega) (by omega);omega
      omega
    · intro i hi a
      change i<N at hi
      have lower : l≤A+i := by by_cases r : l≤A+i; exact r; unfold y at a; rw [if_neg r] at a;omega
      have u := lag (A+i) lower (by omega)
      have bnd := h (A+i) lower (by omega)
      unfold y at a ⊢
      rw [if_pos lower] at a
      rw [if_pos lower,if_pos (by omega : l≤A+(i+1))]
      have t := cost ((v (A+i):Int)-A).toNat (by omega)
      rw [show A+((v (A+i):Int)-A).toNat=v (A+i) by omega] at t
      rw [cost i hi] at bnd
      unfold F at *
      rw [← Nat.add_assoc];omega
    · intro i hi a
      change i<N at hi
      have bnd := R.lowDigits 5 i hi
      unfold y at a ⊢
      by_cases w : l≤A+i
      · rw [if_pos w] at a
        rw [if_pos (by omega : l≤A+(i+1)),← Nat.add_assoc]
        have t := h (A+i) w (by omega)
        have c := R.complement R.p₀ (v (A+i)) (by change _<R.P;omega)
        change R.s (R.P-1-v (A+i))+_=D*R.p₀ at c
        have f := R.s_pos (R.P-1-v (A+i)) (by omega)
        rw [cost i hi] at t
        unfold F at t
        rw [Nat.mul_sub] at t
        have := Nat.mul_le_mul_left D (by omega : 5≤R.p₀)
        omega
      split
      · rw [show A+(i+1)=l by omega];omega
      omega
    intro i hi a
    change i≤N at hi
    have lower : l≤A+i := by by_cases r : l≤A+i; exact r; unfold y at a; rw [if_neg r] at a;omega
    obtain ⟨j,u⟩ := phase (A+i) lower (by omega)
    unfold y
    rw [if_pos lower]
    exact ⟨j,by omega⟩
  exact z

theorem firstTrap {l : Nat} {v : Nat → Nat} (lt : l≤R.P)
    (h : R.Diagonal l R.P v) (phase : R.InPhase l R.P v)
    (lag : ∀ i, l≤i → i≤R.P → v i<i) (init : v l≤R.trapH) :
    v R.P + R.Δ ≤ R.P := by
  let N := b^5
  let q := b^(R.p₀-5)-1
  let A := q*N
  have p := R.pBound
  have pos : 0<N := R.pow_pos 5
  have e : A+N=R.P := by
    unfold A q
    rw [← Nat.succ_mul,show (b^(R.p₀-5)-1).succ=b^(R.p₀-5) by have := R.pow_pos (R.p₀-5);omega]
    unfold N P
    rw [← Nat.pow_add,Nat.sub_add_cancel (by omega : 5≤R.p₀)]
  have gap := R.gapSize
  have low : R.trapH<A := by unfold N at *;omega
  have d := R.low
  have cq : R.s q=D*(R.p₀-5) := by
    have := R.complement (R.p₀-5) 0 (R.pow_pos _)
    rw [Nat.sub_zero,R.s_zero] at this
    unfold q;omega
  have cost (i : Nat) (hi : i<N) : R.s (A+i)=D*(R.p₀-5)+R.s i := by
    unfold A N
    rw [R.prefixSum _ _ i hi,cq]
  let y := fun i => if l≤A+i then (v (A+i):Int)-A else -1
  have z : R.Lag 5 y := R.subTrap e (by omega) h phase p.1 lag cost
  have a := R.lagBase (by decide) (by decide) z
  change y N ≤ _ at a
  unfold y at a
  rw [e,if_pos lt] at a
  unfold N at *
  omega
end ZeroCycle.Short.Radix
